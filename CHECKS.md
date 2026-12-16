# Computational checks

Section 5 of [the paper](paths.pdf) proves both split bounds without enumeration. The [recorded run](evidence/python.txt) checks the 26-cycle in two independent ways and tests the reductions on small examples using exact arithmetic. Run `python3 -B check.py` from this directory, with assertions enabled. No downloads or third-party Python packages are needed.

## Try a complete reduction

The following equations have opposite right-hand sides and the same left-hand side. Every assignment satisfies exactly one of them. Consequently the returned starting string is optimal. The test also rounds its cut table without passing the equations to the recovery procedure.

```sh
python3 -B - <<'PY'
from check import path_instance, verify_pattern
from rounding import round_paths

equations = [(0, 1, 2, 0), (0, 1, 2, 1)]
for compact in (True, False):
    permutation, start = path_instance(equations, compact=compact)
    result = round_paths(permutation, lambda i, j: abs(start[i] - start[j]))
    print(len(permutation), verify_pattern(permutation, result))
PY
```

The output is `3458 2266` with 26-cycles, then `3650 2394` with 14-cycles. The 26-cycle construction requires even counts for every variable and the reference. For arbitrary input use `path_instance(equations * 2, compact=True)`. All sizes and scores in the paper use m **after** this repetition. The default `compact=False` accepts odd counts. Each tuple holds three variable indices and a bit. Positions start at zero. Read the string in permutation order to count the new transitions. For a general system the starting string provides the promised lower bound and can be suboptimal.

* [check.py](check.py) builds the graphs, projects them back in both directions, checks expansion, degrees, signs and colourings, and runs the end-to-end examples. The path constructor for arbitrary 4-regular multigraphs uses a disjoint-set structure. A splice merges two components and never splits their union, so each pair of ports needs just one visit.
* [rounding.py](rounding.py) implements the variance rounding, the diameter and clipping step, and recovery from just the paired permutation and a distance oracle. Return integers or `fractions.Fraction` values. The inputs are promised feasible. The code does not decide the entire system of metric inequalities.
* [matchings.py](matchings.py) constructs seven perfect matchings on d + d vertices for the 14-cycle or ten on d/2 + d/2 for the 26-cycle, where d counts occurrences. This is an exact implementation for reproducibility. The polynomial time bound has a large exponent. Small instances are most practical.

## Independent checks of the 26-cycle proof

Run just this part with `python3 -B -c "from check import verify_block26; print(verify_block26())"`. The result is `(15275, 924)`. The seven chords in `CHORDS26` leave terminals 1, 3, 5, 8, 10, 12, 14, 16, 19, 20, 23 and 25.

Suppressing the terminals leaves a cubic graph on fourteen vertices. The program recovers the run lengths and the offsets +1, −1 and −5 at each even vertex. For sets of one through seven vertices, the minimum boundaries are 3, 4, 5, 6, 7, 6 and 7. The hand proof uses the absence of short cycles and the lengths of the terminal runs.

1. A split with at least six cycle crossings already pays for the smaller terminal shore. The function enumerates all sets of two or four crossing indices. They determine the split up to complementation. Index an edge by its ending vertex. Give vertex i the parity of the number of selected indices at most i. The program counts the crossing chords and checks the minima and multiplicities below.
2. A separate flow calculation chooses six terminals as sources and the other six as sinks, for all 924 choices. It checks unit edge capacities and net outflow +1 or −1 at terminals and zero elsewhere. For a shore with at most six terminals, choose a source set containing them all. Its net outward flow through that shore equals the number of terminals there, so the boundary must have at least that many edges. This proves the split bound independently of the interval enumeration.

The table covers every case in which the cycle alone falls short. Counts identify complementary splits. There are 325 sets of two crossing edges and 14,950 sets of four.

| Cycle crossings | Smaller terminal count | Fewest crossing chords | Splits attaining that minimum |
| ---: | ---: | ---: | ---: |
| 2 | 3 | 2 | 8 |
| 2 | 4 | 3 | 6 |
| 2 | 5 | 4 | 20 |
| 2 | 6 | 4 | 9 |
| 4 | 5 | 1 | 10 |
| 4 | 6 | 2 | 52 |

With 26-cycles the number of cubic vertices per equation falls from 152 to 144. The unsatisfied and satisfied parity comparisons still contribute 10 and 12. For the two contradictory equations the cut value is 422 and the gain is 4 × 422 + 2 × 288 + 2 = 2,266. The program checks the two-sided additive margins at ε = 1/10,000 using rational arithmetic.

## Cut criterion and approximation bounds

For maximum degree at most 3λ, Theorem 3 uses M ≥ 14λb, with b the number of edges missed by a maximum cut. The Python routine chooses the largest multiple q of θ/20 in [0, 7θ] with 4q(1−q) < 14θ for positive θ. At θ = 0 it returns zero. The grid test checks 1,400 positive values through 1/14. Another 10,860 ordered pairs test the local inequality with λ equal to 1 or 7/3, including both clipping boundaries. The tests use rational bisection from below when the largest admissible excess is irrational. A matching with fourteen of fifteen edges cut tests the new threshold on both sides of diameter 14/15. The original coefficient 40 has separate arithmetic checks and a Lean proof.

The table gives the yes–no gap minus twice the allowed error, divided by m. The path margins use the smallest allowed m, including the two fixed ends.

| Block | ε | Minimum m | Graph margin | Path margin |
| --- | ---: | ---: | ---: | ---: |
| 26-cycle | 1/10,000 | 2 | 2211/722500 | 77/108125 |
| 14-cycle | 1/2,000 | 1 | 39/30500 | 17/22875 |

On each compact test the program counts demand-only edges directly from the permutation. Their number q is 8h + 2. The optimum shortfall is q minus the maximum gain, or four times the minimum uncut edge count. The program checks both midpoint estimates and the repeated first word. In the strict recovery example the uncut edge counts are 20 and 16, and the shortfalls are 80 and 64. Both ratios attain 5/4. These guarantees apply to the 26-cycle outputs.

## How the matching computation works

The method follows [Cohen, Sections 2–5](https://arxiv.org/abs/1604.03544v1). Write the adjacency matrix in bipartite form with off-diagonal block A of side n. The nontrivial adjacency roots are controlled by the eigenvalues of AAᵀ after removing one copy of the squared degree. Keep a prefix of the current matching. Average uniformly over completions and over any later matchings.

For each k compute the expected coefficient of zᵏ in det(I + z AAᵀ), the sum of the squared k-row minors. With ℓ unmatched rows and columns, let B be the fixed block plus the mean completion, which adds 1/ℓ in the unmatched rectangle. Let P and Q project to the mean-zero directions on those rows and columns. Their common rank is r = ℓ − 1. Compute

    det(I + z (I + (s−1)P) B (I + (t−1)Q) Bᵀ).

In orthonormal coordinates diagonalizing the two projections, the coefficient of zᵏ sᵖ tᑫ is the sum of squared minors of B using p and q of the projected coordinates. This follows by Cauchy–Binet. Cohen's quadrature and minor formula add this coefficient to the expected order k+j with factor

    binom(r−p, j) binom(r−q, j) / binom(r, j)       for 0 ≤ j ≤ r.

The program evaluates at s,t = 0,…,r. It multiplies B by ℓ to keep integer matrices and divides the order-k terms by ℓ²ᵏ. Each row of the interpolation weights already includes one binomial factor. The weights use a common denominator r! in each variable. A completed matching needs no interpolation.

Remove one factor (1 + degree² z). On the mean-zero space of size n−1, a further full matching uses the same formula with r = n−1 and p = q = k. For the final degree D in {7, 10}, let cₖ be the resulting expected coefficients. The polynomial P with coefficients (−1)ᵏ cₖ in descending order has nonnegative real roots by the bipartite interlacing argument. Its largest root is at most L = 4(D − 1) precisely when all coefficients of P(x + L) are nonnegative. The thresholds are 24 and 36 respectively. Select the first admissible child. Interlacing guarantees that the last child qualifies if all previous ones fail. Relabelling makes the first complete matching the identity.

The code uses only integers and rationals. There are polynomially many matrix evaluations of polynomial size. Entries after scaling and interpolation have polynomial bit length by the determinant bound and the displayed factorial and binomial factors. The number of matching rounds is constant.

## What was compared

* All 264 prefixes of selected matching problems of sizes one to four were compared with averaging every completion. The comparison uses direct Leibniz determinants. For both degrees and side sizes one through ten, an independent Schur complement test checks that 4(D − 1)I − AAᵀ + D²J/n is positive semidefinite, where J is all ones. Through seven, every subset is tested for expansion by at least one or two edges per minority vertex respectively.
* Every split of the 14-cycle block and every permitted assignment and request pattern for the row and column were checked. The parity score was optimized directly over all sixteen column assignments. A separate calculation fixes all 65,536 configurations of the sixteen row ends facing columns. It then optimizes each remaining pair of row bits and each four-bit column independently. This covers all 2⁴⁰ internal settings for each of the sixteen request vectors. Including the eight variable links and forty internal edges gives 60 for even parity and 58 for odd parity.
* All 19,836 labelled simple 4-regular graphs on five to eight vertices were checked, plus a disconnected example and every 4-regular multigraph through order five, starting at order two. The latter count of 2,177 was checked independently by truncated generating functions. Both sets of owners have to recover the given edge multiset, including multiplicities.
* For the 18 multigraphs of orders two and three and the six-position triangle example the program checks the wire contractions on basis labels in both directions. It enumerates the complete single-copy expansion of the auxiliary graph and the old wires. It compares every coefficient with the target expansion over the integers. This tests transport with a possibly nonminimal diagonal. It does not estimate asymptotic rank.
* With 14-cycles, six equation systems give 136 assignments. A separate regression case uses nine occurrences of one variable, including contradictory right-hand sides. Its 5,474-position lift has gain 3,594. The program checks both the generic and the paired path constructions. It checks normalization on 332 cubic cuts, rounds six optimal cut tables and additional rational examples, and tests the variance inequality on a grid of 6,561 probability vectors on the complete graph on four vertices.
* A second pair of equations, `(0, 2, 3, 0)` and `(1, 2, 3, 1)`, tests recovery when the starting string is suboptimal. The supplied cut has size 446. A cut of size 447 misses a matching edge. The optimum is 448. In ten tests, either all four projected cuts miss that edge or exactly one layer is optimal. Each input table beats the starting gain of 2,394. From the permutation and table alone the program recovers a restricted string of gain 2,402 and checks each term of the deficit in Proposition 8.
* With 26-cycles there are eight systems, 146 assignment lifts, eight recoveries of optimal cut values, and ten strict recovery tests. The latter double the second pair above, giving cubic scores 844, 847 and 848. Starting from gain 4,530, the recovery routine reaches 4,546. The test set includes repeated indices and a variable occurring 18 times.
* The 14-cycle stability test uses 30 line metrics. Twelve nonbinary optimizers attain the exception counts by moving every free port. The remaining cases perturb labels, scale the diameter or assign arbitrary line coordinates. The 26-cycle variant adds 40 line metrics, including 16 nonbinary optimizers.
* For the six-position example the tests exhaust the 64 strings and all 4,096 binary assignments on the twelve leaves of its two caterpillars. A dynamic program optimizes each spine independently.

[Lean replay and exact scope](lean/README.md) cover a separate part of the argument.

For the general approximation, `transition_witness(permutation)` returns a string, its gain and the number q of demand-only edges. The program independently counts its transitions and checks that three times the gain is at least q for all 46,233 permutations of lengths one to eight. This calculation does not require the midpoint swap promise.
