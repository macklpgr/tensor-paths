"""Bipartite perfect matchings by Cohen's interlacing construction.

Exact, deterministic and polynomial time. Intended as a small reference
implementation, not for large instances. See the notes in CHECKS.md for
the integer interpolation and the root test. No floating point or network.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial


def transpose(matrix):
    return [list(column) for column in zip(*matrix)]


def multiply(a, b):
    cols = transpose(b)
    products = []
    for row in a:
        entries = [(k, x) for k, x in enumerate(row) if x]
        products.append([sum(x*col[k] for k, x in entries) for col in cols])
    return products


def elementary(matrix):
    """Coefficients of det(I+z*matrix) by the Faddeev-LeVerrier recurrence."""
    n = len(matrix)
    current = [[int(i == j) for i in range(n)] for j in range(n)]
    out = [1]
    for k in range(1, n+1):
        current = multiply(matrix, current)
        trace = sum(current[i][i] for i in range(n))
        coefficient, remainder = divmod(-trace, k)
        assert not remainder
        out.append((-1)**k * coefficient)
        for i in range(n):
            current[i][i] += coefficient
    return out


def add_matching(matrix, targets):
    """Add a complete matching or an initial segment of one."""
    a = [row[:] for row in matrix]
    for i, j in enumerate(targets):
        a[i][j] += 1
    return a


@lru_cache(maxsize=16)
def weights(r):
    """Lagrange weights at 0,...,r contracted against binom(r-p,t).

    Entry i,t equals r! times sum_p [s^p] L_i(s) * binom(r-p,t).
    """
    answer = []
    for i in range(r+1):
        coeff = [(-1)**(r-i)*comb(r, i)]
        for j in range(r+1):
            if j != i:
                coeff = [a-j*b for a, b in zip([0]+coeff, coeff+[0])]
        answer.append([sum(c*comb(r-p, t) for p, c in enumerate(coeff))
                       for t in range(r+1)])
    return answer


def scaled_rows(b, indices):
    """Matrices (I+(s-1)*P)B for s=0,...,l-1.

    P projects onto the mean-zero subspace on the given l coordinates.
    B is already scaled by l. Its rows there are congruent modulo l.
    """
    n, l = len(b), len(indices)
    mean = [sum(b[i][j] for i in indices)//l for j in range(n)]
    assert all(l*mean[j] == sum(b[i][j] for i in indices) for j in range(n))
    return [[[u+s*(x-u) for x, u in zip(row, mean)] if i in indices else row
             for i, row in enumerate(b)] for s in range(l)]


def partial_moments(previous, prefix):
    """Expected squared-minor sums after completing the current matching."""
    n = len(previous)
    assert len(set(prefix)) == len(prefix) and set(prefix) <= set(range(n))
    a = add_matching(previous, prefix)
    rows = set(range(len(prefix), n))
    cols = set(range(n))-set(prefix)
    l = len(rows)
    if not l:
        return elementary(multiply(a, transpose(a)))
    # B = l times (the fixed matrix + the mean of the random matching).
    b = [[l*x+int(i in rows and j in cols) for j, x in enumerate(row)]
         for i, row in enumerate(a)]
    xs = scaled_rows(b, rows)
    ys = scaled_rows(transpose(b), cols)
    r = l-1
    w = weights(r)
    acc = [[0]*(n+1) for _ in range(l)]
    for i, x in enumerate(xs):
        for j, y in enumerate(ys):
            coeff = elementary(multiply(x, y))
            for t in range(l):
                factor = w[i][t]*w[j][t]
                if factor:
                    for k in range(n+1-t):
                        acc[t][k] += factor*coeff[k]
    moment = [Fraction(0)]*(n+1)
    for t in range(l):
        den = factorial(r)**2 * comb(r, t)
        for k in range(n+1-t):
            moment[k+t] += Fraction(acc[t][k], den*l**(2*k))
    return moment


def nontrivial(moment, degree):
    """Remove the one forced squared singular value degree^2."""
    out = [moment[0]]
    for x in moment[1:-1]:
        out.append(x-degree*degree*out[-1])
    assert moment[-1] == degree*degree*out[-1]
    return out


def complete_step(moment):
    """Add a fresh random full matching on the two mean-zero spaces."""
    size = len(moment)-1
    return [sum(moment[k]*Fraction(comb(size-k, j-k)**2, comb(size, j-k))
                for k in range(j+1)) for j in range(size+1)]


def root_bound(moment, bound=24):
    """For real roots, p(x+bound) has nonnegative coefficients iff max root <= bound."""
    size = len(moment)-1
    return all(sum((-1)**k*moment[k]*comb(size-k, j-k)*bound**(j-k)
                   for k in range(j+1)) >= 0 for j in range(size+1))


def qualifies(previous, prefix, degree, total=7):
    """The current matching is number degree, numbered 1,...,total."""
    c = nontrivial(partial_moments(previous, prefix), degree)
    for _ in range(total-degree):
        c = complete_step(c)
    return root_bound(c, 4*(total-1))


def cohen_matchings(n, total=7):
    """Return total matchings on n+n vertices with nontrivial norm <= 2 sqrt(total-1)."""
    if total not in (7, 10):
        raise ValueError("Use degree seven or ten.")
    if n < 1:
        raise ValueError("At least one occurrence is required.")
    matrix = [[0]*n for _ in range(n)]
    output = []
    for degree in range(1, total+1):
        # The first matching can be fixed by relabelling the right side.
        targets = list(range(n)) if degree == 1 else []
        while len(targets) < n:
            available = [j for j in range(n) if j not in targets]
            # The final child inherits the bound if the others fail.
            for j in available:
                if j == available[-1] or qualifies(matrix, targets+[j], degree, total):
                    targets.append(j)
                    break
        matrix = add_matching(matrix, targets)
        output.append([(i, n+j) for i, j in enumerate(targets)])
    c = nontrivial(elementary(multiply(matrix, transpose(matrix))), total)
    if not root_bound(c, 4*(total-1)):
        raise ArithmeticError("The squared singular-value check failed.")
    return output
