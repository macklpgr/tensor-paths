# Replaying the Lean checks

Use Lean 4.24.0 and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The replay uses a clean checkout of that revision, with its dependencies and compiled Mathlib cache. A compatible environment can be prepared in a separate directory with Git, elan and Lake.

```sh
git clone --filter=blob:none https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout --detach f897ebcf72cd16f89ab4577d0c826cd14afaafc7
export MATHLIB_ROOT="$PWD/mathlib4"
(cd "$MATHLIB_ROOT" && lake exe cache get)
export LEAN4_ROOT="$(cd "$MATHLIB_ROOT" && lean --print-prefix)"
```

With these two variables set, run from the folder containing `paths.tex`.

```sh
python3 -B lean/replay.py
```

The [replay script](replay.py) checks tracked dependency revisions and the Lean version. It stages the nine local source files into a fresh temporary directory, compiles them in dependency order with one worker and inspects all named axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. It reuses compiled upstream dependencies. It does not rebuild the Lean compiler or Mathlib from source.

## Statement map

The paper and the Python algorithm now use M ≥ 14λb. The Lean files retain a proof under M ≥ 40λb, with clipping at 4θ. This gives the cubic threshold 40/41. Both constructions meet that bound since the smaller supplied fraction is 211/216. The rational mesh and the improvement to 14/15 are proved by hand in Section 4.

* [Rounding](Rounding.lean) defines a simple graph by symmetric loopless neighbour sets. Its score sums over directed incidences and divides by two. `Graph.round` gives the variance margin of Lemma 4 on odd-degree graphs.
* [Clipping](Clipping.lean) proves the earlier pointwise estimate with coefficients 16θ and 1/5. [Metric](Metric.lean) defines the pseudometric, Ptolemy and homogeneous three-site mass tests. Repeated labels are allowed. Homogeneity obtains the normalized test by dividing by the squared total mass when positive.
* [Criterion](Criterion.lean) aggregates the local inequalities. In the large-diameter case, `Graph.keepBetter` gives the numerical upper bound by the larger of the supplied and rounded scores. `Graph.lowScore` handles small diameters. `Graph.roundTable` proves the existence of a cut dominating the table given the supplied cut. [Equality](Equality.lean) proves `Graph.exactness` for any finite nonempty vertex type with all degrees odd and bounded by 3L, L at least one. Given a maximum cut value M with M at least 40L times the deficit, it proves attainment, the upper bound for every admissible table and the characterization of every optimizer. The paper removes isolates first. Lean uses the three-site version throughout. Both versions require Ptolemy. The full mass result follows by inclusion and feasibility of cuts.
* [Stars](Stars.lean) verifies the cut and three-site upper-threshold equivalences in Theorem 1 given the old and new port owners, after cancelling common edges. It also verifies the two numerical gap inequalities for the 14-cycle variant (h/305 and N/915) for every real m at least one. The improved inequalities for h/289 and N/865 are proved in the manuscript and checked by exact arithmetic in [Python](../check.py).
* [Pieces](Pieces.lean) checks the 14-vertex split bound, the row and column normalization losses with every allowed external request, and the optimized parity score. Each finite statement uses kernel-checked `decide` and has an empty axiom list. The wiring, expander argument and assembly into an equation system are separate hand proofs.
* [Prism](Prism.lean) uses an arbitrary finite index set of matched pairs and an arbitrary successor permutation on their vertices. It verifies the twelve-position permutation, its fixed block boundaries, the comparison with the two-layer graph score in both directions, the complementary blocks, and the restricted gain including the two end increments. The upper bound assumes a bound on the two base-graph scores and that the end increments are each at most one. Scores sum the eleven edges inside each block. Common inter-block edges and the bridge cancel by hand.
* [Stability](Stability.lean) proves the two-pair estimate in Proposition 8 for every admissible table and the aggregate port inequality for a given subset of ports whose centre assignments agree. The count of those ports and the final assembly with the two matching layers are hand proofs.

The hand proof for the 26-cycle, the supplementary enumeration and flows, and the ten-matching construction lie outside the formalization. It does not prove the generic splicing procedure, the construction of the cubic graphs, the tensor statements, the complexity reductions, running times, the additional estimates and examples after Theorem 3, the leaf application, or the cited theorems. The rounding program in the proof is an existence argument in Lean. See the [recorded output](../evidence/lean.txt).
