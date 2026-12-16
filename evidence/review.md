# Scope of verification

The [paper](../paths.pdf) uses two variable blocks. The [computation guide](../CHECKS.md) explains both constructions and the [Lean notes](../lean/README.md) identify the formal statements. The [README](../README.md) records authorship and review status.

| Claim | Evidence | Limit |
| --- | --- | --- |
| 14-cycle split bound | Interval proof, exhaustive Python check, Lean theorem | Applies to the seven-matching construction |
| 26-cycle split bound | Direct proof by suppressing terminals, plus 15,275 boundary sets and 924 balanced flows | Neither computation is needed for the proof. The 26-cycle is outside Lean |
| Cut criterion | Hand proof and exact rational tests at M ≥ 14λb | Lean proves the earlier M ≥ 40λb criterion, sufficient for both reductions |
| Equation scores | Normalization proof and direct optimization over the forty interior bits | The direct test uses the displayed wiring |
| Approximation thresholds | Exact arithmetic for both gaps, midpoint tests and the fixed word | The sharp 283/284 and 5/4 guarantees concern the 26-cycle outputs |
| Paired permutation | Lean identities within blocks and complete Python examples | The bridge and common inter-block edges cancel by hand |
| Tensor transport | Linear maps and grouping, small exact basis computations | The computations do not evaluate asymptotic rank |
| Hardness | Reduction from the gap in Håstad’s proof | Spectral hypotheses enter only the tensor hardness claim |

## Distinctions that matter

* The metric classes both require Ptolemy. Only the size of the support in the mass test changes. The four-cycle with sides 1/2 and diagonals 1 passes all mass tests as an average of two cuts, but violates Ptolemy.
* The equality of values in Theorem 7 is a promise on the constructed outputs. The two words describe one optimum. Other maximizing strings arise by changing ports whose centres agree.
* Recovery uses which edges the starting cut crosses. A high score alone cannot ensure consistent requests at a row. The alternating cut in the recovered pair order crosses every cycle edge, chord, expander edge and variable-to-row link. Both constructions have tests in which recovery strictly improves the starting score.
* In Proposition 8 the exceptional set can depend on the table and diameter pair. Sharpness uses one normalized optimum. It does not require the same movable ports for all optima.
