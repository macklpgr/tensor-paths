"""Exact finite checks for the binary-path and odd-degree reductions.

Run python3 check.py.  Standard library only, no network or external data.
All vertices and paths are zero-based.  Edges are unordered pairs.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from random import Random

import sys

from matchings import cohen_matchings, complete_step, nontrivial, partial_moments
from rounding import (clipping_threshold, lift, normalize, read_prism, round_paths,
                      round_probabilities, round_table, score as score_table,
                      transition_witness)


def edge(x, y):
    return min(x, y), max(x, y)


def pairs(seq):
    return [edge(x, y) for x, y in zip(seq, seq[1:])]


def degrees(n, edges):
    counts = Counter(i for e in edges for i in e)
    assert set(counts) <= set(range(n))
    return [counts[i] for i in range(n)]


def regular(n, edges, degree, simple=True):
    assert degrees(n, edges) == [degree] * n
    if simple:
        assert len(edges) == len(set(edges)) and all(i < j for i, j in edges)


class Classes:
    def __init__(self, n):
        self.parents = list(range(n))
        self.sizes = [1] * n

    def find(self, i):
        while self.parents[i] != i:
            self.parents[i] = self.parents[self.parents[i]]
            i = self.parents[i]
        return i

    def merge(self, i, j):
        i, j = self.find(i), self.find(j)
        if i == j:
            return False
        if self.sizes[i] < self.sizes[j]:
            i, j = j, i
        self.parents[j] = i
        self.sizes[i] += self.sizes[j]
        return True


def components(n, edges):
    c = Classes(n)
    for i, j in edges:
        c.merge(i, j)
    return [c.find(i) for i in range(n)]


def enumerate_regular(n, k):
    """List labeled simple k-regular graphs without isomorphism reduction."""
    def generate(deficits, partial):
        vertices = [i for i, d in enumerate(deficits) if d]
        if not vertices:
            yield partial
            return
        if max(deficits) >= len(vertices):
            return
        i = vertices[0]
        for neighbors in combinations(vertices[1:], deficits[i]):
            left = deficits.copy()
            left[i] = 0
            for j in neighbors:
                left[j] -= 1
            yield from generate(left, partial + [(i, j) for j in neighbors])

    yield from generate([k]*n, [])


def cut(edges, bits):
    return sum(bits[i] != bits[j] for i, j in edges)


def construct_paths(n, edges):
    """Supply is range(3*n). Numbers 3*i, 3*i+1, 3*i+2 are ports, centre, port."""
    regular(n, edges, 4, simple=False)
    assert n >= 2 and all(i <= j for i, j in edges)
    adjacency = [[] for _ in range(n)]
    for k, (i, j) in enumerate(edges):
        adjacency[i].append((j, k))
        adjacency[j].append((i, k))
    # Walking unused edges in an even graph always closes at the starting point.
    # We only need an orientation, so no assembly of full Euler tours is needed.
    used, tips = set(), [[] for _ in range(n)]
    for i in range(n):
        while adjacency[i]:
            u = i
            while adjacency[u]:
                v, k = adjacency[u].pop()
                if k not in used:
                    used.add(k)
                    tips[v].append(3*u+1)
                    u = v
            assert u == i
    assert all(len(t) == 2 for t in tips)

    links = [(3*i-1, 3*i) for i in range(1, n)]
    dsu = Classes(3*n)
    for a, b in links:
        dsu.merge(a, b)
    for i, (a, b) in enumerate(tips):
        dsu.merge(3*i, a)
        dsu.merge(3*i+2, b)
    for i in range(n):
        # A splice preserves the union of labels, so earlier unions stay valid.
        if dsu.merge(3*i, 3*i+2):
            tips[i].reverse()
    adj = [[] for _ in range(3*n)]
    for i, (a, b) in enumerate(tips):
        links.extend([(3*i, a), (3*i+2, b)])
    for i, j in links:
        adj[i].append(j)
        adj[j].append(i)
    path, last = [0], None
    while path[-1] != 3*n-1:
        nxt, = (v for v in adj[path[-1]] if v != last)
        last = path[-1]
        path.append(nxt)
        assert len(path) <= 3*n
    return path


def verify_paths(n, edges, order):
    """Check the certificate in BOTH directions without using its construction."""
    regular(n, edges, 4, simple=False)
    assert n >= 2 and all(i <= j for i, j in edges)
    supply = list(range(3*n))
    assert sorted(order) == supply and order[0] == 0 and order[-1] == 3*n-1
    middle = set(supply[1::3])
    assert set(order[1::3]) == middle
    shared = set(pairs(supply)) & set(pairs(order))
    connectors = {(3*i-1, 3*i) for i in range(1, n)}
    assert set(pairs(order)[2::3]) == connectors
    assert len(shared) == len(connectors) + sum(i == j for i, j in edges)
    for start, finish in [(supply, order), (order, supply)]:
        owner = {x: start[i-i%3+1]//3 for i, x in enumerate(start)}
        spokes = set(pairs(finish)) - connectors
        assert degrees(3*n, spokes) == [1, 2, 1]*n
        assert all((i in middle) != (j in middle) for i, j in spokes)
        assert Counter(edge(owner[i], owner[j]) for i, j in spokes) == Counter(edges)


def swap_permutation(order, fixed=True):
    """Relabel (S_A,rev D_B) as the identity and swap corresponding A/B parties."""
    k = len(order)
    left = list(range(k))
    supply = left + [k+x for x in reversed(order)]
    renumber = {v: i for i, v in enumerate(supply)}
    p = [renumber[(v+k) % (2*k)] for v in supply]
    if fixed:
        p = [0] + [x+1 for x in p] + [2*k+1]
    a = int(fixed)
    assert all(p[p[i]] == i for i in range(len(p)))
    assert {i for i, j in enumerate(p) if i == j} == ({0, 2*k+1} if fixed else set())
    assert set(p[a:a+k]) == set(range(a+k, a+2*k))
    return p


def check_gain(edges, order, bits):
    """The two maximizing orientations may need different global complements."""
    k = len(order)
    supply = list(range(k))
    val = cut(edges, bits)
    first = [b for b in bits for _ in range(3)]
    flip = 1 ^ bits[0] ^ bits[order[1]//3]
    second = [flip ^ bits[order[3*(i//3)+1]//3] for i in range(k)]
    by_label = dict(zip(order, second))
    assert first[0] != by_label[0]
    for start, finish, colors in [(supply, order, first), (order, supply, by_label)]:
        assert cut(pairs(finish), colors) - cut(pairs(start), colors) == val
    for fixed in [False, True]:
        perm = swap_permutation(order, fixed)
        lifted = first + second[::-1]
        if fixed:
            lifted = [first[0]] + lifted + [second[0]]
        assert cut(pairs(perm), lifted) - cut(pairs(list(range(len(perm)))), lifted) == (
            2*val + 2*int(fixed))


def cycle(n):
    return pairs(list(range(n))+[0])


BLOCK = cycle(14) + [(0, 7), (2, 9), (4, 11)]
FREE = [i for i, d in enumerate(degrees(14, BLOCK)) if d == 2]
CHORDS26 = [(0, 17), (2, 11), (4, 21), (6, 15), (7, 24), (9, 18), (13, 22)]
BLOCK26 = cycle(26) + CHORDS26
FREE26 = [i for i, d in enumerate(degrees(26, BLOCK26)) if d == 2]
ROW = [[int(c) for c in s] for s in ("1100", "1100", "1001", "0110")]


def best_columns(row):
    return [int(sum(x ^ (i != j) for i, x in enumerate(row)) > 2) for j in range(4)]


def score(row, col):
    return sum((row[i] ^ col[j]) == (i != j) for i in range(4) for j in range(4))


def check_small_pieces():
    assert sorted(i%2 for i in FREE) == [0]*4 + [1]*4
    for bits in product(range(2), repeat=14):
        r = sum(bits[i] for i in FREE)
        assert cut(BLOCK, bits) >= min(r, 8-r)
    for k in [4, 6]:
        for bits in product(range(2), repeat=k):
            for target in product(range(2), repeat=k):
                if k == 6 and target[0] != target[3]:
                    continue
                losses = cut(cycle(k), bits) + sum(i != j for i, j in zip(bits, target))
                assert losses >= min(sum(target), k-sum(target))
    for row in product(range(2), repeat=4):
        best = max(score(row, col) for col in product(range(2), repeat=4))
        assert best == score(row, best_columns(row)) == 12-2*(sum(row)%2)


def check_equation():
    """Optimize the 40 actual cycle bits, with no normalization assumption."""
    fields = list(product(range(2), repeat=4))
    # Match the cyclic order in cubic(). The four row ports face columns.
    # Fix these sixteen bits, then maximize the remaining disjoint pieces.
    def order(sides, available):
        return [available[side].pop() for side in sides]

    rows, columns = [], []
    for i in range(4):
        ports = order(ROW[i], [[2, 4], [1, 5]])
        costs = {}
        for field in fields:
            best = [0, 0]
            for a, b in product(range(2), repeat=2):
                x = [a, 0, 0, b, 0, 0]
                for j, bit in zip(ports, field):
                    x[j] = bit
                for r in (0, 1):
                    best[r] = max(best[r], cut(cycle(6), x)+(a == r)+(b != r))
            costs[field] = best
        rows.append(costs)
    for j in range(4):
        sides = [ROW[i][j] ^ (i == j) for i in range(4)]
        ports = order(sides, [[0, 2], [1, 3]])
        columns.append({field: max(cut(cycle(4), x)+sum(x[k] != b for k, b in zip(ports, field))
                                   for x in fields) for field in fields})
    optimum = [0]*16
    for matrix in product(fields, repeat=4):
        fixed = sum(c[col] for c, col in zip(columns, zip(*matrix)))
        a, b, c, d = [row[f] for row, f in zip(rows, matrix)]
        for k, (u, v, w, z) in enumerate(fields):
            optimum[k] = max(optimum[k], fixed+a[u]+b[v]+c[w]+d[z])
    assert optimum == [60-2*(sum(bits)%2) for bits in fields]
    return min(optimum), max(optimum)


def small_matchings(d):
    """Small examples only. Verify expansion directly instead of computing spectra."""
    assert 1 <= d <= 7
    match = [[(i, d+(i+j)%d) for i in range(d)] for j in range(7)]
    edges = sum(match, [])
    regular(2*d, edges, 7, simple=False)
    for bits in product(range(2), repeat=2*d):
        assert cut(edges, bits) >= min(sum(bits), 2*d-sum(bits))
    return match


def determinant(a):
    """Leibniz expansion for the small independent checks only."""
    n = len(a)
    result = 0
    for p in permutations(range(n)):
        sign = (-1)**sum(p[i] > p[j] for i, j in combinations(range(n), 2))
        result += sign*prod(a[i][j] for i, j in enumerate(p))
    return result


def minors(a):
    """Direct sum of squared minors, independent of the trace formula."""
    n = len(a)
    return [sum(determinant([[a[i][j] for j in cols] for i in rows])**2
                for rows in combinations(range(n), k)
                for cols in combinations(range(n), k)) for k in range(n+1)]


def verify_spectrum(n, matchings, degree=7):
    """Independent test of 4(degree-1) I - A A^T + degree^2 J/n by Schur complements."""
    matrix = [[0]*n for _ in range(n)]
    assert len(matchings) == degree
    for matching in matchings:
        assert sorted(i for i, _ in matching) == list(range(n))
        assert sorted(j for _, j in matching) == list(range(n, 2*n))
        for i, j in matching:
            matrix[i][j-n] += 1
    a = [[4*(degree-1)*int(i == j)+Q(degree**2, n)-sum(x*y for x, y in zip(row, col))
          for j, col in enumerate(matrix)] for i, row in enumerate(matrix)]
    while a:
        pivot = a[0][0]
        assert pivot >= 0
        if not pivot:
            assert not any(a[0])
        a = [[a[i][j]-(a[i][0]*a[0][j]/pivot if pivot else 0)
              for j in range(1, len(a))] for i in range(1, len(a))]


def check_matchings():
    prefixes = 0
    for n in range(1, 5):
        for degree in (0, 2, 5):
            a = [[0]*n for _ in range(n)]
            for t in range(degree):
                for i in range(n):
                    a[i][(i+t*t)%n] += 1
            direct = {}
            for p in permutations(range(n)):
                b = [row[:] for row in a]
                for i, j in enumerate(p):
                    b[i][j] += 1
                direct[p] = minors(b)
            for length in range(n+1):
                for start in permutations(range(n), length):
                    rows = [m for p, m in direct.items() if p[:length] == start]
                    expected = [Q(sum(col), len(rows)) for col in zip(*rows)]
                    assert partial_moments(a, start) == expected
                    if length == 0:
                        assert complete_step(nontrivial(minors(a), degree)) == (
                            nontrivial(expected, degree+1))
                    prefixes += 1
    for n in range(1, 11):
        chosen = cohen_matchings(n)
        verify_spectrum(n, chosen)
        if n <= 7:
            # Exhaust subsets. Compare with a different family of matchings.
            graph = sum(chosen, [])
            for bits in product(range(2), repeat=2*n):
                assert cut(graph, bits) >= min(sum(bits), 2*n-sum(bits))
            small_matchings(n)
    return prefixes


def cubic(monomials, values, matchings=cohen_matchings, *, compact=False):
    """Input is a list (i,j,k,b) for x_i+x_j+x_k=b mod 2. Variables are integers.

    A matching factory takes d occurrences and returns seven perfect matchings
    from 0,...,d-1 to d,...,2d-1. Its union must have edge expansion >= 1.
    With compact=True, all multiplicities must be even. The factory is
    then called with (d//2, 10) and must give expansion at least two.
    The default uses Cohen's interlacing algorithm in exact arithmetic.
    """
    m = len(monomials)
    assert m and all(all(isinstance(k, int) for k in eq) for eq in monomials)
    assert all(eq[3] in (0, 1) for eq in monomials)
    counts = Counter(k for eq in monomials for k in (*eq[:3], None))
    palette, coloring, rings, extra = [], [], [[], []], []
    bits = dict(values)
    bits[None] = 0

    def ring(k, value, parity=0):
        base = len(palette)
        ids = list(range(base, base+k))
        palette.extend((j%2)^parity for j in range(k))
        coloring.extend(palette[i]^value for i in ids)
        for i in range(k):
            rings[i%2].append(edge(ids[i], ids[(i+1)%k]))
        return ids

    def link(a, b):
        extra.append(edge(a, b))

    def sockets(ids):
        return [[i for i in ids if palette[i] == b] for b in (0, 1)]

    contacts = {}
    for x, d in counts.items():
        contacts[x] = [[], []]
        ports = []
        if compact:
            if d%2:
                raise ValueError("Repeat the list twice to make every multiplicity even.")
            size, chords, free, half = 26, CHORDS26, FREE26, d//2
            links = matchings(half, 10)
        else:
            size, chords, free, half = 14, BLOCK[-3:], FREE, d
            links = matchings(half)
        for j in range(2*half):
            block = ring(size, bits[x])
            for a, b in chords:
                link(block[a], block[b])
            sides = sockets([block[u] for u in free])
            side = int(j >= half)
            for reserved in ((0, 1) if compact else (side,)):
                contacts[x][reserved].append(sides[reserved].pop())
            ports.append(sides[side]+sides[1-side])
        for t, matching in enumerate(links):
            assert sorted(a for a, b in matching) == list(range(half))
            assert sorted(b for a, b in matching) == list(range(half, 2*half))
            for a, b in matching:
                u, v = ports[a][t], ports[b][t]
                assert palette[u] != palette[v]
                link(u, v)
    correct = 0
    for a, b, c, rhs in monomials:
        var = [a, b, c, None]
        shift = [rhs, 0, 0, 0]
        row = [bits[x]^s for x, s in zip(var, shift)]
        correct += sum(row)%2 == 0
        cols = [sockets(ring(4, y)) for y in best_columns(row)]
        for i, x in enumerate(var):
            r = ring(6, row[i])
            for j in [0, 3]:
                link(r[j], contacts[x][1^palette[r[j]]^shift[i]].pop())
            free = sockets([r[1], r[2], r[4], r[5]])
            for j in range(4):
                side = ROW[i][j]
                link(free[side].pop(), cols[j][side^(i == j)].pop())
    h = len(coloring)
    graph = rings[0]+rings[1]+extra
    assert h == (144 if compact else 152)*m and len(graph) == 3*h//2
    assert cut(graph, coloring) == len(graph)-6*m+2*correct
    return graph, coloring, [*rings, extra]


def verify_cubic(graph, colors):
    h = 2*len(graph)//3
    regular(h, graph, 3)
    for edges in colors:
        regular(h, edges, 1)
    assert Counter(graph) == Counter(sum(colors, []))
    assert len(set(components(h, graph))) == 1
    neighbors = [set() for _ in range(h)]
    for i, j in graph:
        neighbors[i].add(j)
        neighbors[j].add(i)
    assert all(not neighbors[i] & neighbors[j] for i, j in graph)


def decode(equations, bits):
    """Recover the equation assignment by taking just the two majorities."""
    counts = Counter(k for eq in equations for k in (*eq[:3], None))
    votes = {}
    base = 0
    for x, d in counts.items():
        block_bits = []
        for _ in range(2*d):
            encoded = [bits[base+j] ^ (j%2) for j in FREE]
            block_bits.append(int(sum(encoded) > 4))
            base += 14
        votes[x] = int(sum(block_bits) > d)
    ref = votes.pop(None)
    return {i: x^ref for i, x in votes.items()}


def recover(equations, graph, order, perm, bits):
    """Audit the reverse inequalities on an arbitrary string in supply order."""
    k = len(order)
    h = len(bits[1:1+k])//6
    gain = cut(pairs(perm), bits) - cut(pairs(list(range(len(bits)))), bits)
    left = bits[1:1+k][1::3]
    second = bits[1+k:-1][::-1]
    right = [0]*(2*h)
    for owner, bit in zip(order[1::3], second[1::3]):
        right[owner//3] = bit
    best = max([a[b:b+h] for a in (left, right) for b in (0, h)],
               key=lambda c: cut(graph, c))
    size = cut(graph, best)
    assert gain <= 4*size + 2*h + 2
    assignment = decode(equations, best)
    sat = sum((assignment[i]^assignment[j]^assignment[l]) == b for i, j, l, b in equations)
    assert size <= 222*len(equations)+2*sat
    return assignment


def check_chain(equations):
    var = sorted({i for eq in equations for i in eq[:3]})
    h = 152*len(equations)
    previous = None
    rng = Random(813)
    for assignment in product(range(2), repeat=len(var)):
        graph, bits, coloring = cubic(equations, dict(zip(var, assignment)))
        if previous is None:
            previous = graph
            verify_cubic(graph, coloring)
            prism = graph + [(i+h, j+h) for i, j in graph] + [(i, i+h) for i in range(h)]
            order = construct_paths(2*h, prism)
            verify_paths(2*h, prism, order)
            perm = swap_permutation(order)
            for _ in range(6):
                recover(equations, graph, order, perm, [rng.randrange(2) for _ in perm])
        assert graph == previous
        paired = bits + [1-x for x in bits]
        assert cut(prism, paired) == 2*cut(graph, bits)+h
        check_gain(prism, order, paired)
        left = [x for x in paired for _ in range(3)]
        shift = 1 ^ left[0] ^ left[order[1]]
        right = [paired[j//3] ^ shift for j in order[1::3] for _ in range(3)]
        assert sum(left) == sum(right) == 3*h and left[0] != right[0]
        string = [left[0]] + left + right[::-1] + [right[0]]
        assert recover(equations, graph, order, perm, string) == dict(zip(var, assignment))
        for j in rng.sample(range(len(string)), 7):
            string[j] ^= 1
        recover(equations, graph, order, perm, string)
    return 2**len(var)


def check_clipping():
    """Exact mesh checks and edge tests for the 14-lambda criterion."""
    def z(x):
        return x*(1-x)

    for j in range(1, 1401):
        t = Q(j, 19600)
        q = clipping_threshold(t)
        assert (20*q/t).denominator == 1 and q < 7*t
        assert z(q) < 7*t/2 <= z(q+t/20)
        assert 2*t/(1-3*t)+12*t*t <= 69*t/20 <= z(q)
    count = 0
    for t in [Q(0), Q(1, 1000), Q(1, 40), Q(1, 20), Q(1, 15), Q(1, 14)]:
        q = clipping_threshold(t)
        A = 4*z(q)
        assert (1-2*q)**2 == 1-A > 0
        for lam in [Q(1), Q(7, 3)]:
            grid = {Q(i, 24) for i in range(25)} | {q/2, q, 1-q, 1-q/2, 2*t, 1-2*t}
            sites = []
            for x in sorted(grid):
                c = min(q, x, 1-x)
                v = (x-c)/(1-2*c)
                # Approach the largest admissible s from below by bisection.
                lo, hi = Q(0), min(x, 1-x)
                for _ in range(18):
                    u = (lo+hi)/2
                    if lam*u*u <= t*(u+z(x)):
                        lo = u
                    else:
                        hi = u
                s = hi if lam*hi*hi <= t*(hi+z(x)) else lo
                assert s+s*s <= z(q)-8*t*t+(1-A)*z(v)/(3*lam)
                if c < q:
                    assert s+s*s <= z(c)+8*t*t
                sites.append((x, s, v))
            for (x, s, v), (y, u, w) in product(sites, repeat=2):
                r = min(1, x+y-2*x*y+s+u+2*s*u)
                V = v+w-2*v*w
                assert r <= V+A*(1-V)+(1-A)*(z(v)+z(w))/(3*lam)
                count += 1
    # Fourteen cut edges out of fifteen, strictly below the earlier 40/41.
    graph = [(2*i, 2*i+1) for i in range(15)]
    baseline = [0, 1]*14+[0, 0]
    for d in (Q(93, 100), Q(14, 15), Q(15, 16), Q(1)):
        result = round_table(graph, baseline, lambda i, j: d*((i ^ j) & 1))
        assert cut(graph, result) == (15 if d >= Q(14, 15) else 14)
    return count


def arithmetic():
    epsilon = Q(1, 2000)
    gap = 1-4*epsilon
    assert 223 > 40*5 and 223+5 == 228
    assert gap-2*Q(152, 305) == Q(39, 30500) > 0
    assert 4*gap-2*Q(12*152+2, 915) == Q(17, 22875) > 0
    # Legacy constants in the Lean certificate.
    for j in range(101):
        t = Q(j, 4000)
        h = 4*t
        assert (13+33*t)*t/5 <= h-3*h*h
        assert (1+6*t)*(1-8*t)**2 <= 1
        assert 1-16*t >= Q(3, 5)
    for k in range(3, 102, 2):
        q = k*(k+1)-1
        assert (q-3*k)%2 == 0 and q > 3*k
        M = q+k+1
        w = Q(1, 2*k*k*M)
        den = (1+w)*(1+k*k*w)
        ab, ac, bc = 1/(1+w), 1/(1+k*k*w), (k+1)**2*w/den
        assert max(ab, ac, bc)*2 <= ab+ac+bc
        assert q*ab+(k+1)*ac+k*bc-M == w*(1-k*k*M*w)/den > 0
    return gap


def wire_transfer(supply, demand, centers):
    """Single-copy basis calculation with a diagonal indexed by all wire labels.

    Keep common wires. At each new spoke use the auxiliary label at the
    new centre and the old wire at the port. At the old centre contract
    the auxiliary label with the old spoke via the equality functional.
    Integer multiplicities test that no cancellations are needed.
    """
    old, new = pairs(supply), pairs(demand)
    fixed = set(old) & set(new)

    def port(e):
        p, = [i for i in e if i not in centers]
        return p

    moved = {port(e): k for k, e in enumerate(old) if e not in fixed}
    assert set(moved) == {port(e) for e in new if e not in fixed}
    leg = {p: j for j, p in enumerate(moved)}
    keep = {e: old.index(e) for e in fixed}
    coefficients = Counter()
    auxiliary = list(product(range(2), repeat=len(moved)))
    for x in product(range(2), repeat=len(old)):
        for y in auxiliary:
            if any(x[k] != y[leg[p]] for p, k in moved.items()):
                continue
            output = []
            for e in new:
                if e in fixed:
                    output.append((x[keep[e]],)*2)
                else:
                    p = port(e)
                    output.append(tuple(x[moved[p]] if i == p else y[leg[p]] for i in e))
            coefficients[tuple(output)] += 1
    actual = {tuple((b, b) for b in x): 1 for x in product(range(2), repeat=len(new))}
    assert coefficients == actual


def enumerate_multi(n):
    """All labelled 4-regular multigraphs. A loop uses two degree slots."""
    def visit(i, j, left, edges):
        if i == n:
            assert not any(left)
            yield edges
        elif not left[i]:
            yield from visit(i+1, i+1, left, edges)
        elif j < n:
            bound = left[i]//2 if i == j else min(left[i], left[j])
            for count in range(bound+1):
                rest = left.copy()
                rest[i] -= count
                rest[j] -= count
                yield from visit(i, j+1, rest, edges + [(i, j)]*count)
    yield from visit(0, 0, [4]*n, [])


def check_all_multi():
    # Count separately by the coefficient of x_1^4 ... x_n^4 in
    # the truncated product over i<=j of 1/(1-x_i*x_j).
    totals = []
    for n in range(2, 6):
        coefficients = {(0,)*n: 1}
        for i in range(n):
            for j in range(i, n):
                updated = Counter()
                for degrees_so_far, total in coefficients.items():
                    powers = list(degrees_so_far)
                    while max(powers) <= 4:
                        updated[tuple(powers)] += total
                        powers[i] += 1
                        powers[j] += 1
                coefficients = updated
        graphs = set()
        for edges in enumerate_multi(n):
            assert tuple(edges) not in graphs
            graphs.add(tuple(edges))
            demand = construct_paths(n, edges)
            verify_paths(n, edges, demand)
            if n <= 3:
                supply = list(range(3*n))
                centers = set(supply[1::3])
                wire_transfer(supply, demand, centers)
                wire_transfer(demand, supply, centers)
        assert len(graphs) == coefficients[(4,)*n]
        totals.append(len(graphs))
    return totals


def check_multigraphs():
    # Include empty projections, parallel edges and mixed loop patterns.
    cases = [
        (2, [(0, 1)]*4),
        (2, [(0, 0), (0, 1), (0, 1), (1, 1)]),
        (2, [(0, 0)]*2+[(1, 1)]*2),
        (3, [(0, 1), (1, 2), (0, 2)]*2),
        (4, [(0, 0)]*2 + [(1, 2), (1, 3), (2, 3)]*2),
    ]
    for n, edges in cases:
        path = construct_paths(n, edges)
        verify_paths(n, edges, path)
        for b in product(range(2), repeat=n):
            check_gain(edges, path, b)
    return len(cases)


def baseline_assignment(equations):
    """Conditional expectation, with repeated indices cancelled in pairs."""
    variables = sorted({i for eq in equations for i in eq[:3]})
    parity = []
    for a, b, c, rhs in equations:
        support = {a} ^ {b} ^ {c}
        assert support
        parity.append((support, rhs))
    assignment = {}
    for v in variables:
        requests = []
        for support, rhs in parity:
            if max(support) == v:
                requests.append(rhs ^ (sum(assignment[i] for i in support if i < v) % 2))
        assignment[v] = int(2*sum(requests) > len(requests))
    assert 2*sum(assignment[a]^assignment[b]^assignment[c] == rhs
                 for a, b, c, rhs in equations) >= len(equations)
    return assignment


def paired_prism(graph, matching, baseline):
    """Keep the matching pairs in ring order, permuting within each pair only."""
    h = 2*len(matching)
    origin = [i for pair in matching for i in sorted(pair, key=baseline.__getitem__)]
    assert sorted(origin) == list(range(h)) and [baseline[i] for i in origin] == [0, 1]*(h//2)
    rank = {v: i for i, v in enumerate(origin)}
    H = sorted(edge(rank[i], rank[j]) for i, j in graph)
    adj = [set() for _ in range(h)]
    for i, j in H:
        if (i ^ j) != 1:
            adj[i].add(j)
            adj[j].add(i)
    assert all(len(s) == 2 for s in adj)
    successor = {}
    for i in range(h):
        while adj[i]:
            j = min(adj[i])
            adj[i].remove(j)
            adj[j].remove(i)
            successor[i] = j
            i = j
    assert sorted(successor.values()) == list(range(h))
    prism = [(2*i+t, 2*j+t) for i, j in H for t in (0, 1)]
    prism.extend((2*i, 2*i+1) for i in range(h))
    demand = []
    for u in range(0, h, 2):
        v = u+1
        a, b = 6*successor[v], 6*successor[u]
        demand += [6*u, 6*v+1, a+2, a+3, 6*v+4, 6*v,
                   6*u+5, 6*u+1, b+2, b+3, 6*u+4, 6*v+5]
    verify_paths(2*h, prism, demand)
    permutation = swap_permutation(demand)
    assert read_prism(permutation)[0] == H
    return H, origin, permutation


def path_instance(equations, *, compact=False):
    """Produce the involution and promised starting string from an equation list."""
    graph, baseline, colors = cubic(equations, baseline_assignment(equations), compact=compact)
    _, origin, perm = paired_prism(graph, colors[0], baseline)
    return perm, lift([baseline[i] for i in origin])


def verify_pattern(perm, string):
    assert len(perm) == len(string)
    assert string == [1-x for x in reversed(string)] and string[0] == string[1]
    a = string[1:len(string)//2]
    assert len(a)%12 == 0
    assert all(''.join(map(str, a[j:j+12])) in ('000111111000', '111000000111')
               for j in range(0, len(a), 12))
    return cut(pairs(perm), string)-cut(pairs(list(range(len(perm)))), string)


def paired_checks(equations, *, compact=False):
    graph, baseline, colors = cubic(equations, baseline_assignment(equations), compact=compact)
    m = len(equations)
    assert cut(graph, baseline) >= len(graph)-5*m
    verify_cubic(graph, colors)
    H, origin, perm = paired_prism(graph, colors[0], baseline)
    if compact:
        h = len(origin)
        q = len(set(pairs(perm))-set(pairs(range(len(perm)))))
        first = [int(b) for b in "000111111000"]*(h//2)
        word = [0]+first+[1-x for x in reversed(first)]+[1]
        assert word == lift([baseline[i] for i in origin])
        start = verify_pattern(perm, word)
        assert q == 8*h+2 and start >= 1132*m+2
        assert Q(start, 1136*m+2) > Q(283, 284)
        assert q-start == 4*(len(graph)-cut(graph, baseline)) <= 20*m
    rng = Random(125*m)
    count = 0
    variables = sorted({i for eq in equations for i in eq[:3]})
    examples = []
    for vals in product(range(2), repeat=len(variables)):
        g, bits, _ = cubic(equations, dict(zip(variables, vals)), compact=compact)
        assert g == graph
        arranged = [bits[i] for i in origin]
        string = lift(arranged)
        expected = 4*cut(graph, bits)+2*len(bits)+2
        assert verify_pattern(perm, string) == expected
        assert cut(H, normalize(H, arranged)) == cut(graph, bits)
        for i in rng.sample(range(len(bits)), 5):
            arranged[i] ^= 1
        assert verify_pattern(perm, lift(normalize(H, arranged))) >= 4*cut(H, arranged)+2*len(bits)+2
        examples.append((expected, string))
        count += 1
    for _ in range(10):
        bits = [rng.randrange(2) for _ in origin]
        assert verify_pattern(perm, lift(normalize(H, bits))) >= 4*cut(H, bits)+2*len(bits)+2
    # A cut at the true optimum must be recovered exactly, even without side data.
    expected, best = max(examples)
    if compact:
        M = (expected-2*h-2)//4
        assert abs(expected-(1134*m+2)) <= 2*m == Q(len(perm)-2, 864)
        assert abs(M-Q(423*m, 2)) <= Q(m, 2) == Q(h, 288)
        assert q-expected == 4*(len(graph)-M) >= 16*m
        assert Q(q-start, q-expected) <= Q(5, 4)
    answer = round_paths(perm, lambda i, j: abs(best[i]-best[j]))
    assert verify_pattern(perm, answer) == expected
    return count, perm, best, expected


def check_continuous(perm, optimum, expected):
    """Test feasible tables with exact arithmetic throughout.

    A line segment of length at most 1 works by the cut decomposition.
    For the three-site tripod at parameter t we use the mass calculation
    from the parity counterexample. The tests include positive excess s.
    """
    count = 0
    for t in (Q(0), Q(1, 10), Q(1, 2), Q(1)):
        d = [[0, 1-t*t, (1+t)/2], [1-t*t, 0, (1+t)/2], [(1+t)/2, (1+t)/2, 0]]
        labels = [2 if i%47 == 0 else x for i, x in enumerate(optimum)]
        result = round_paths(perm, lambda i, j: d[labels[i]][labels[j]])
        assert verify_pattern(perm, result) <= expected
        count += 1
    for scale in (Q(1), Q(40, 41), Q(9, 10), Q(0)):
        coords = [scale*(b+(1-2*b)*Q(i%17, 70)) for i, b in enumerate(optimum)]
        result = round_paths(perm, lambda i, j: abs(coords[i]-coords[j]))
        assert verify_pattern(perm, result) <= expected
        count += 1
    # A non-cubic odd graph, with an isolate, covers the scaled threshold.
    graph = [(0, i) for i in range(1, 8)]
    for scale in (Q(98, 101), Q(280, 283), Q(99, 100), Q(1)):
        coords = [scale*Q(i, 7) for i in range(8)] + [Q(1)]
        assert cut(graph, round_table(graph, [0]+[1]*8,
                   lambda i, j: abs(coords[i]-coords[j]), Q(7, 3))) == 7
    return count


def check_stability(perm, optimum, expected):
    """Identify all free ports. Move them while preserving the score, then perturb."""
    n = len(perm)
    h = (n-2)//12
    m = h//(144 if sum(j < 14 for i, j in read_prism(perm)[0]) == 14 else 152)
    size = (expected-2*h-2)//4
    exceptions = 4*(3*h//2-size)
    assert 0 < exceptions <= 20*m and 8*h-exceptions == expected-2

    def owner(p):
        return 2+3*((p-1)//3)

    ports = [(p, owner(p), perm[owner(perm[p])])
             for p in range(1, n-1) if owner(p) != p]
    free = [p for p, i, j in ports if optimum[i] == optimum[j]]
    assert len(free) == exceptions and not {1, n-2}.intersection(free)
    old, new = pairs(list(range(n))), pairs(perm)
    rng = Random(173)
    for trial in range(5):
        coords = [Q(v) for v in optimum]
        for p in free:
            coords[p] = Q(1, 2) if trial == 0 else Q(rng.randrange(1, 100), 100)
        if trial == 2:
            for j in rng.sample(range(n), 17):
                coords[j] = Q(rng.randrange(101), 100)
        if trial == 3:
            coords = [x*Q(999, 1000) for x in coords]
        if trial == 4:
            coords = [Q(rng.randrange(101), 100) for _ in coords]
        distance = lambda i, j: abs(coords[i]-coords[j])
        eta = expected-score_table(new, distance)+score_table(old, distance)
        low, high = min(coords), max(coords)
        side = [2*x > low+high for x in coords]
        same = [p for p, i, j in ports if side[i] == side[j]]
        assert len(same) >= exceptions
        erase = set(same[:exceptions])
        radii = [min(x-low, high-x) for x in coords]
        assert sum(r for i, r in enumerate(radii) if i not in erase) <= 81*eta
        if trial in (0, 1):
            assert eta == 0 and {i for i, r in enumerate(radii) if r} == set(free)
        if trial == 0 and m == 1:
            assert verify_pattern(perm, round_paths(perm, distance)) == expected
    return exceptions


def check_rounding():
    graph = list(combinations(range(4), 2))
    grid = [Q(i, 8) for i in range(9)]
    # K4 is the extremal cubic example. Check every rational point in a grid.
    for v in product(grid, repeat=4):
        bits = round_probabilities(graph, v)
        assert cut(graph, bits) <= 4
    return len(grid)**4


def check_strict_recovery(*, compact=False):
    """Exercise all four layer choices when the supplied cut is suboptimal."""
    equations = [(0, 2, 3, 0), (1, 2, 3, 1)]
    if compact:
        equations *= 2
    before, optimum = (844, 848) if compact else (446, 448)
    initial = baseline_assignment(equations)
    graph, baseline, colors = cubic(equations, initial, compact=compact)
    H, order, perm = paired_prism(graph, colors[0], baseline)
    decoded, layers = read_prism(perm)
    assert decoded == H
    # The greedy assignment is all zero. Changing x_1 satisfies every equation.
    assert not any(initial.values())
    initial[1] = 1
    same_graph, bits, _ = cubic(equations, initial, compact=compact)
    assert graph == same_graph
    optimal = [bits[i] for i in order]
    damaged = optimal.copy()
    v = next(i for i, j in H if i >= 2 and optimal[i] == optimal[j])
    damaged[v] ^= 1
    assert damaged[v] == damaged[v ^ 1]  # The chosen matching edge is uncut.
    assert (cut(graph, baseline), cut(H, damaged), cut(H, optimal)) == (before, optimum-1, optimum)
    assert cut(H, normalize(H, damaged)) == optimum
    start = verify_pattern(perm, lift([baseline[i] for i in order]))
    best = verify_pattern(perm, lift(optimal))
    assert (start, best) == ((4530, 4546) if compact else (2394, 2402))
    if compact:
        q = len(set(pairs(perm))-set(pairs(range(len(perm)))))
        assert Q(q-start, q-best) == Q(5, 4)
        assert Q(len(graph)-before, len(graph)-optimum) == Q(5, 4)
    n = len(perm)
    old, new = pairs(list(range(n))), pairs(perm)

    def owner(p):
        return 2+3*((p-1)//3)

    ports = [(p, owner(p), perm[owner(perm[p])])
             for p in range(1, n-1) if owner(p) != p]
    count = 0
    # With no winning layer all four miss the matching. Otherwise exactly one
    # layer is optimal. Endpoints are unaffected by the change at v.
    for winner in (None, 0, 1, 2, 3):
        labels = [None]*n
        for k, part in enumerate(layers):
            assignment = optimal if k == winner else damaged
            for pos, bit in zip(part, assignment):
                labels[pos] = bit ^ (k%2)
        for p, i, j in ports:
            labels[p] = labels[i]
        labels[0], labels[-1] = labels[1], labels[-2]
        assert labels[0] != labels[-1] and None not in labels
        # Test a cut and the three-site metric from the parity example.
        for t in (Q(0), Q(1, 1000)):
            sites = labels.copy()
            if t:
                p = next(p for p, i, j in ports if labels[i] != labels[j] and p not in (1, n-2))
                sites[p] = 2
            a, b = 1-t*t, (1+t)/2
            table = [[0, a, b], [a, 0, b], [b, b, 0]]
            def distance(i, j):
                return table[sites[i]][sites[j]]

            value = score_table(new, distance) - score_table(old, distance)
            projected = [sum(distance(part[i], part[j]) for i, j in H) for part in layers]
            assert projected == [a*(optimum if k == winner else optimum-1) for k in range(4)]
            result = round_paths(perm, distance)
            assert start < value < verify_pattern(perm, result) == best
            # Reconcile the deficit of Proposition 8 term by term.
            loss = sum(distance(i, j)-distance(j, p)+distance(i, p) for p, i, j in ports)
            ends = sum(1-distance(e, perm[z])+distance(e, z) for e, z in ((0, 1), (n-1, n-2)))
            vertical = sum(1-distance(u, v) for k in (0, 2) for u, v in zip(layers[k], layers[k+1]))
            base = sum(optimum-s for s in projected)
            assert min(loss, ends, vertical, base) >= 0
            assert best-value == loss+ends+vertical+base
            count += 1
    return count


def parsimony(order, leaves):
    """Minimize the changes on the spine by dynamic programming."""
    cost = (0, 0)
    for i in order:
        cost = [min(cost[x], 1+cost[1-x]) + (x != leaves[2*i]) + (x != leaves[2*i+1])
                for x in (0, 1)]
    return min(cost)


def six_positions():
    a = list(range(6))
    b = [0, 3, 4, 1, 2, 5]
    assert all(b[b[i]] == i for i in a)
    best = max(cut(pairs(b), x)-cut(pairs(a), x) for x in product(range(2), repeat=6))
    assert best == 2 and cut(pairs(b), '001100')-cut(pairs(a), '001100') == 2
    distances = [parsimony(b, labels)-parsimony(a, labels)
                 for labels in product(range(2), repeat=12)]
    assert min(distances) == -best and max(distances) == best
    for old, new in [(a, b), (b, a)]:
        wire_transfer(old, new, {0, 2, 4})
        common = set(pairs(old)) & set(pairs(new))
        assert common == {(1, 2), (3, 4)}
        owner = {j: i//2 for i, j in enumerate(old)}
        spokes = set(pairs(new))-common
        assert sorted(edge(owner[i], owner[j]) for i, j in spokes) == [(0, 1), (0, 2), (1, 2)]
        assert all((i+j)%2 for i, j in spokes)
        d = lambda i, j: Q(3, 4)*int(owner[i] != owner[j])
        assert score_table(pairs(new), d)-score_table(pairs(old), d) == Q(9, 4)


def verify_block26():
    """Enumerate short boundaries, then independently route each balanced split."""
    assert sorted(i%2 for i in FREE26) == [0]*6 + [1]*6
    assert all(j-i in (9, 17) for i, j in CHORDS26)
    # Suppress the terminal runs in exactly the cyclic order of the block.
    ends = sorted(i for chord in CHORDS26 for i in chord)
    runs = [(j-i)%26-1 for i, j in zip(ends, ends[1:]+ends[:1])]
    assert runs == [1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 2, 0, 1, 1]
    assert max(runs[i-1]+runs[i] for i in range(14)) == 2
    core = cycle(14)+[edge(ends.index(i), ends.index(j)) for i, j in CHORDS26]
    assert sorted(core) == sorted(edge(i, (i+t)%14)
                                  for i in range(0, 14, 2) for t in (1, -1, -5))
    boundaries = [min(sum((i in A) != (j in A) for i, j in core)
                      for A in combinations(range(14), r)) for r in range(1, 8)]
    assert boundaries == [3, 4, 5, 6, 7, 6, 7]
    minima, frequencies = {}, Counter()
    count = 0
    for k in (2, 4):
        for ends in combinations(range(26), k):
            side = [sum(i >= b for b in ends)%2 for i in range(26)]
            t = sum(side[i] for i in FREE26)
            t = min(t, 12-t)
            c = cut(CHORDS26, side)
            assert cut(BLOCK26, side) == k+c >= t
            if t > k:
                minima[k, t] = min(c, minima.get((k, t), 8))
                frequencies[k, t, c] += 1
            count += 1
    assert minima == {(2, 3): 2, (2, 4): 3, (2, 5): 4, (2, 6): 4, (4, 5): 1, (4, 6): 2}
    assert [frequencies[k, t, minima[k, t]] for k, t in sorted(minima)] == [8, 6, 20, 9, 10, 52]
    assert count == 15275
    # Give each edge unit capacity in either direction. The signed residual
    # capacity of the reverse arc becomes two when it may cancel a unit.
    splits = 0
    for chosen in combinations(FREE26, 6):
        cap = [{} for _ in range(28)]
        for a, b in BLOCK26:
            cap[a][b] = cap[b][a] = 1
        for i in FREE26:
            a, b = (26, i) if i in chosen else (i, 27)
            cap[a][b], cap[b][a] = 1, 0
        for _ in range(6):
            queue = [26]
            prev = {26: None}
            for i in queue:
                if 27 in prev:
                    break
                for j, available in cap[i].items():
                    if available and j not in prev:
                        prev[j] = i
                        queue.append(j)
            assert 27 in prev
            j = 27
            while j != 26:
                i = prev[j]
                cap[i][j] -= 1
                cap[j][i] += 1
                j = i
        assert all(sum(1-cap[i][j] for j in cap[i] if j < 26)
                   == (1 if i in chosen else -int(i in FREE26)) for i in range(26))
        assert all(0 <= cap[i][j] <= 2 and cap[i][j]+cap[j][i] == 2 for i, j in BLOCK26)
        splits += 1
    assert splits == 924
    return count, splits


def compact_checks(cases):
    gap = 1-4*Q(1, 10000)
    assert 211 > 40*5 and 211+5 == 216
    assert gap-2*Q(144, 289) == Q(2211, 722500) > 0
    assert 4*gap-2*Q(1729, 865) == Q(77, 108125) > 0
    assert Q(4*211+288, 4*212+288) == Q(283, 284)
    for n in range(1, 11):
        links = cohen_matchings(n, 10)
        verify_spectrum(n, links, 10)
        if n <= 7:
            graph = sum(links, [])
            for bits in product(range(2), repeat=2*n):
                assert cut(graph, bits) >= 2*min(sum(bits), 2*n-sum(bits))
    print("Degree ten: independent spectral checks through side size 10, expansion through 7.")
    tests = [c*2 for c in cases] + [cases[2], [(8, 8, 8, b) for b in (1, 1, 0)]*2]
    results = [paired_checks(c, compact=True) for c in tests]
    print("26-cycle assignment lifts and optimal tables recovered:", sum(x[0] for x in results), len(results))
    print("26-cycle sharp exception counts:", [check_stability(*x[1:]) for x in results])
    perm, start = path_instance(cases[2], compact=True)
    assert len(perm) == 3458 and verify_pattern(perm, start) == 2266
    assert verify_pattern(perm, round_paths(perm, lambda i, j: abs(start[i]-start[j]))) == 2266
    print("Two contradictory equations with 26-cycles: 3458 positions, gain 2266.")
    print("26-cycle strict recovery tests:", check_strict_recovery(compact=True))
    print("26-cycle gap per equation at epsilon 1/10000:", gap)
    print("Midpoint errors, fixed word and sharp 5/4 shortfall checks passed.")


def main():
    if not __debug__:
        sys.exit("Run without -O so assertions are active.")
    print("Gap per equation at epsilon 1/2000:", arithmetic())
    print("Matching prefixes compared with all completions:", check_matchings())
    print("Degree seven: independent spectral checks through side size 10, expansion through 7.")
    check_small_pieces()
    print("Block, row, column and parity checks passed.")
    print("Unrestricted equation optima for odd and even requests:", *check_equation())
    print("Clipping at coefficient 14: 1400 positive mesh tests, edge pairs:", check_clipping())
    totals = []
    for n in range(5, 9):
        count = 0
        for edges in enumerate_regular(n, 4):
            path = construct_paths(n, edges)
            verify_paths(n, edges, path)
            swap_permutation(path)
            count += 1
            if n == 5:
                print("K5 demand (zero-based):", path)
                for b in product(range(2), repeat=n):
                    check_gain(edges, path, b)
        totals.append(count)
    assert totals == [1, 15, 465, 19355]
    print("Simple labelled 4-regular graphs for orders 5 to 8:", totals)
    disjoint = [(i+5*k, j+5*k) for k in range(3) for i, j in combinations(range(5), 2)]
    verify_paths(15, disjoint, construct_paths(15, disjoint))
    print("Multigraph examples including loops:", check_multigraphs())
    multi = check_all_multi()
    assert multi == [3, 15, 138, 2021]
    print("All labelled 4-regular multigraphs for orders 2 to 5:", multi)
    cases = [
        [(0, 1, 2, b)] for b in (0, 1)
    ] + [
        [(0, 1, 2, 0), (0, 1, 2, 1)],
        [(0, 1, 2, 0), (2, 3, 4, 1)],
        [(0, 1, 2, 1), (3, 4, 5, 0)],
        [(0, 1, 2, 1), (1, 2, 3, 0), (0, 1, 3, 1), (0, 2, 3, 1)],
    ]
    n = sum(check_chain(c) for c in cases)
    print("Full parity-to-swaps assignment lifts:", n)
    print("Reverse checks on lifted, perturbed and arbitrary strings:", 2*n+6*len(cases))
    six_positions()
    print("Six positions: binary gain 2, metric witness 9/4.")
    print("Single-copy wire transfer in both directions:", 2*(1+sum(multi[:2])))
    print("Parsimony on all 4096 leaf assignments: maximum difference 2.")
    print("Rational rounding inputs on K4:", check_rounding())
    checks = [paired_checks(c) for c in cases]
    assert sum(row[0] for row in checks) == n
    print("Paired prism lifts with the two allowed blocks:", n)
    print("Normalization on exact, perturbed and arbitrary cuts:", 2*n+10*len(cases))
    print("Optimal cut tables recovered from permutations alone:", len(cases))
    print("Additional rational path tables rounded:", check_continuous(*checks[0][1:]))
    print("Strict improvements above the supplied gain, with all four layer choices:", check_strict_recovery())
    print("Sharp exception counts:", [check_stability(*row[1:]) for row in checks])
    print("Stability on 30 tables including 12 exact nonbinary maximizers passed.")
    perm, start = path_instance(cases[2])
    assert len(perm) == 3650 and verify_pattern(perm, start) == 2394
    leaves = [x for x in start for _ in range(2)]
    assert parsimony(perm, leaves)-parsimony(range(len(perm)), leaves) == 2394
    print("Two contradictory equations: 3650 positions, gain and parsimony difference 2394.")
    # Three repeated occurrences per equation, including an inconsistent pair.
    # This takes one variable beyond the small cyclic matching test family.
    repeated = [(8, 8, 8, rhs) for rhs in [1, 1, 0]]
    graph, baseline, colors = cubic(repeated, baseline_assignment(repeated))
    verify_cubic(graph, colors)
    assert decode(repeated, baseline) == {8: 1} and cut(graph, baseline) == 670
    H, origin, perm = paired_prism(graph, colors[0], baseline)
    lifted = lift([baseline[i] for i in origin])
    assert len(perm) == 5474 and verify_pattern(perm, lifted) == 3594
    assert verify_pattern(perm, round_paths(perm, lambda i, j: abs(lifted[i]-lifted[j]))) == 3594
    print("Nine occurrences of one variable: 5474 positions, gain 3594.")
    count = 0
    for n in range(1, 9):
        natural = pairs(list(range(n)))
        for order in permutations(range(n)):
            bits, guaranteed, q = transition_witness(order)
            assert q == len(set(pairs(order))-set(natural))
            assert q <= 3*guaranteed and guaranteed == cut(pairs(order), bits)-cut(natural, bits)
            count += 1
    print("General one-third guarantee on all permutations through size 8:", count)
    print("26-cycle boundary sets and balanced flows:", *verify_block26())
    print("Suppressed boundaries, chord minima and their multiplicities passed.")
    compact_checks(cases)
    print("All checks passed.")


if __name__ == "__main__":
    main()
