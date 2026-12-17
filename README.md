# The cost of reordering a tensor path

**Mack Grenfell** · 16 December 2026

[Paper](paths.pdf) · [LaTeX](paths.tex) · [Worked examples](CHECKS.md) · [Lean checks](lean/README.md) · [Scope of verification](evidence/review.md) · [Citation](#citation)

**This preprint is primarily AI-generated and has not been peer reviewed.** Mack Grenfell reports human checks of the earlier version. The 26-cycle proof, stronger cut criterion and revised approximation bounds have had AI and computational checks only. OpenAI systems developed the arguments and wrote the manuscript, figures and programs. Earlier AI feedback included Astra and Gemini Neon.

## Results

Write a bit at each position of a path. How many extra transitions can a permutation create? Even if the permutation fixes the two endpoints and swaps each interior position with one across the midpoint, estimating the maximum gain to additive error **N/865** is NP-hard.

* **Theorem 1** encodes any 4-regular multigraph on m ≥ 2 vertices by two paths on 3m parties. The extra shared diagonal rate in either direction equals the base-two logarithm of the graph tensor’s asymptotic rank, over every field. This identity is unconditional.
* **Theorem 3** gives a cut criterion for graphs with odd nonzero degrees. For a simple cubic graph it suffices to cut **14/15** of the edges. Given such a cut, the algorithm rounds a rational feasible metric table without losing score. The Lean certificate covers the earlier 40/41 criterion, which also suffices for the reduction.
* **Theorem 7** proves NP-hardness for transition gain and both Ptolemaic metric optima. All three agree on every output of the reduction. They can differ elsewhere. The six-position example in Section 3 has gain 2 and metric optimum 9/4.
* **Tensor hardness is conditional.** The proof assumes the mass inequality for three-party spectral points and Ptolemy for four-party spectral points. An upper bound on the exponent for just the constructed cubic graphs would suffice. The conversion uses local linear maps at fixed parties and gives no bound on physical success probabilities.
* **Proposition 8** bounds how far a near-optimal table can be from two sites, allowing a sharp number of exceptional ports.

**Both cycle bounds are proved by hand.** The proof of the N/865 bound suppresses the twelve terminals of the 26-cycle and counts them component by component. Enumeration and unit-capacity flows provide independent checks. The 14-cycle construction accepts arbitrary occurrence counts and gives N/915.

Both constructions admit an optimal string whose first interior half consists of the words `000111111000` and `111000000111`. Reverse that half and flip every bit to get the second half. Each endpoint copies its neighbour.

On the 26-cycle outputs alone, repeating the first word gives more than 283/284 of optimum. Every fixed larger fraction is NP-hard. Midpoint estimates have additive errors at most h/288 for the graph and (N−2)/864 for the paths. The supplied cut and its word lift give a sharp factor of 5/4 for minimizing uncut edges and the shortfall from the number of new edges, respectively.

For any permutation, let q count the new edges missing from the original path. The function `transition_witness` in [rounding.py](rounding.py) finds a string of gain at least q/3 in polynomial time. The gain optimum, both metric optima and the shared-bit rate all lie between the returned gain and q without spectral assumptions.

## Reproduce

Run from this directory. The recorded checks used Python 3.15.2 and pdfTeX 1.40.29 from TeX Live 2026. Python requires only the standard library.

```sh
python3 -B check.py
mkdir -p build
export SOURCE_DATE_EPOCH=1797379200
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=build paths.tex
done
```

All figures and references are in the single TeX source. The packages include TikZ, Palatino, Helvetica, microtype and hyperref. Different toolchains can produce different PDF bytes.

The [computation guide](CHECKS.md) gives examples on 3,458 and 3,650 positions. The [Python output](evidence/python.txt) records the 26-cycle checks, the rational clipping tests and the unrestricted equation scores. The [Lean instructions](lean/README.md) list the pinned dependencies, proof interfaces and scope. The [replay output](evidence/lean.txt) includes all module digests and axiom reports.

The [SHA-256 manifest](SHA256SUMS) covers all supplied files except itself. Run `shasum -a 256 -c SHA256SUMS` here to verify it.

## Citation

[Mack Grenfell](https://orcid.org/0009-0009-6690-5121) (contributor). *The cost of reordering a tensor path*. Preprint, 2026. [GitHub release v1](https://github.com/macklpgr/tensor-paths/releases/tag/v1).

The text is primarily AI-generated. The [citation file](CITATION.cff) lists names for contributor credit only.

[Source and checks at `e247a1c146aa`](https://github.com/macklpgr/tensor-paths/tree/e247a1c146aa4b2790ecf56d4bdcfdbc21fd4a2c) · [Original release PDF](https://github.com/macklpgr/tensor-paths/releases/download/v1/tensor-paths.pdf)

SHA-256 of the release PDF

`f16d3c4d0d8d18bc54411895fdb902b621a493245eeb692f910337edac590639`
