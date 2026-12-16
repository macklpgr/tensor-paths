"""Rebuild the local modules with a pinned prebuilt Mathlib and check axiom reports."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
REV = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
ENGINE = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ["Rounding", "Clipping", "Metric", "Criterion", "Equality", "Stars", "Prism", "Stability", "Pieces"]
BAD = re.compile(r"\b(?:axiom|admit|sorry|sorryAx|unsafe|native_decide|implemented_by|implementedBy|ofReduceBool|extern|run_cmd|compile_inductive)\b|debug\.skipKernelTC")


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def pin(folder, rev):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=folder, text=True).strip()
    require(git("rev-parse", "HEAD") == rev, f"Unexpected revision in {folder.name}")
    require(not git("status", "--porcelain", "--untracked-files=no"), f"Changes in {folder.name}")


def main():
    library = Path(os.environ["MATHLIB_ROOT"]).resolve()
    tool = Path(os.environ["LEAN4_ROOT"]).resolve()
    lean = tool / "bin" / "lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require("version 4.24.0," in version and ENGINE in version, version)
    print("Lean 4.24.0", ENGINE)
    pin(library, REV)
    print("Mathlib", REV)
    manifest = (library / "lake-manifest.json").read_bytes()
    print("Mathlib manifest sha256", sha256(manifest).hexdigest())
    roots = [library]
    for spec in json.loads(manifest)["packages"]:
        pkg = library / ".lake/packages" / spec["name"]
        pin(pkg, spec["rev"])
        roots.append(pkg)
        print("dependency", spec["name"], spec["rev"])
    require({f.stem for f in ROOT.glob("*.lean")} == set(MODULES), "Unexpected module list")
    reports = set()
    with tempfile.TemporaryDirectory(prefix="tensor-paths-") as tmp:
        build = Path(tmp)
        search = [build] + [p / ".lake/build/lib/lean" for p in roots] + [tool / "lib/lean"]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)), LEAN_NUM_THREADS="1")
        env.pop("LEAN_SRC_PATH", None)
        for mod in MODULES:
            file = mod+".lean"
            data = (ROOT / file).read_bytes()
            source = data.decode()
            require(not BAD.search(source), f"Inspect source in {file}")
            print(sha256(data).hexdigest(), file, flush=True)
            (build / file).write_bytes(data)
            expected = re.findall(r"^#print axioms\s+(\S+)", source, re.M)
            proc = subprocess.run([lean, "-j", "1", "-DautoImplicit=false", "-DElab.async=false",
                                   "-o", mod+".olean", file], cwd=build, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(proc.stdout, end="", flush=True)
            require(proc.returncode == 0 and (build/(mod+".olean")).is_file(), f"Lean failed: {mod}")
            lines = proc.stdout.splitlines()
            require(len(lines) == len(expected) > 0, f"Unexpected diagnostics for {mod}")
            for name, line in zip(expected, lines):
                match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
                pure = line == f"'{name}' does not depend on any axioms"
                ok = match and match[1] == name and set(match[2].split(", ")) <= ALLOWED
                require(pure or ok, f"Unexpected axiom report for {name}")
                require(name not in reports, f"Repeated report {name}")
                reports.add(name)
            require(data == (build / file).read_bytes() == (ROOT / file).read_bytes(),
                    f"Source changed during check: {mod}")
    require({"TensorPaths.Graph.keepBetter", "TensorPaths.Graph.exactness", "TensorPaths.Graph.round",
             "TensorPaths.Stars.cutEquivalence", "TensorPaths.Stars.metricEquivalence",
             "TensorPaths.Paired.doubledUpper", "TensorPaths.Paired.restrictedLift",
             "TensorPaths.pairedStability", "TensorPaths.portBudget",
             "TensorPaths.Pieces.block", "TensorPaths.Pieces.row",
             "TensorPaths.Pieces.parity", "TensorPaths.Pieces.column"} <= reports, "Missing result")
    print("PASS", len(MODULES), "modules,", len(reports), "named axiom reports")


if __name__ == "__main__":
    main()
