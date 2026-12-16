"""Exact rational rounding for promised inputs. Standard library, zero-based.

round_table takes a simple graph, a baseline cut (a sequence of bits), and
a rational distance oracle d(i,j). round_paths takes just the constructed
permutation and such an oracle. Feasibility of the table and membership in
the promised family are assumptions. Assertions help audit intermediate
steps and are not general membership tests.
"""
from fractions import Fraction
from itertools import combinations


def score(edges, distance):
    return sum(distance(i, j) for i, j in edges)


def cut(edges, bits):
    return sum(bits[i] != bits[j] for i, j in edges)


def adjacency(edges, n):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        assert 0 <= i < j < n and j not in adj[i]
        adj[i].add(j)
        adj[j].add(i)
    return adj


def round_probabilities(edges, probabilities):
    """Return a cut at least as large as independent expectation plus variance."""
    v = [Fraction(x) for x in probabilities]
    adj = adjacency(edges, len(v))
    active = [i for i, nb in enumerate(adj) if nb]
    assert all(0 <= x <= 1 for x in v)
    assert all(len(adj[i]) % 2 for i in active)
    target = score(edges, lambda i, j: v[i]+v[j]-2*v[i]*v[j])
    target += sum(v[i]*(1-v[i]) for i in active)

    def slope(i):
        return sum(1-2*v[j] for j in adj[i])

    # A move never makes an integral vertex fractional, so one scan suffices.
    for i, j in edges:
        if 0 < v[i] < 1 and 0 < v[j] < 1:
            derivative = slope(i)-slope(j)-2*v[i]+2*v[j]
            t = min(1-v[i], v[j]) if derivative >= 0 else -min(v[i], 1-v[j])
            v[i] += t
            v[j] -= t
    for i in active:
        if 0 < v[i] < 1:
            assert all(v[j] in (0, 1) for j in adj[i]) and slope(i) != 0
            v[i] = int(slope(i) > 0)
    bits = [int(x) for x in v]
    assert cut(edges, bits) >= target
    return bits


def clipping_threshold(theta):
    """Largest mesh point q with 4q(1-q) < 14 theta for positive theta."""
    theta = Fraction(theta)
    assert 0 <= theta <= Fraction(1, 14)
    if not theta:
        return Fraction(0)
    for j in range(140, -1, -1):
        q = j*theta/20
        if 4*q*(1-q) < 14*theta:
            assert 0 <= q < Fraction(1, 2) and 20*q*(1-q) >= 69*theta
            return q
    raise AssertionError("Zero must be admissible.")


def round_table(edges, baseline, distance, scale=1):
    """Cut criterion with rational lambda = scale. Isolates are immaterial."""
    lam = Fraction(scale)
    adj = adjacency(edges, len(baseline))
    active = [i for i, nb in enumerate(adj) if nb]
    assert lam >= 1 and edges and all(x in (0, 1) for x in baseline)
    assert all(len(adj[i]) % 2 and len(adj[i]) <= 3*lam for i in active)
    size = cut(edges, baseline)
    assert size >= 14*lam*(len(edges)-size)
    d, a, b = max((Fraction(distance(i, j)), i, j)
                  for i, j in combinations(active, 2))
    assert 0 <= d <= 1
    result = list(baseline)
    if d >= 14*lam/(1+14*lam):
        q = clipping_threshold(lam*(1-d)/d)
        v = [0]*len(baseline)
        for i in active:
            x = (1+(distance(a, i)-distance(b, i))/d)/2
            assert 0 <= x <= 1
            v[i] = max(0, min(1, (x-q)/(1-2*q)))
        rounded = round_probabilities(edges, v)
        if cut(edges, rounded) > size:
            result = rounded
    assert cut(edges, result) >= score(edges, distance)
    return result


def read_prism(perm):
    """Extract H and the four centre lists from the special ordering."""
    h, rem = divmod(len(perm)-2, 12)
    assert not rem and h > 0 and perm[0] == 0 and perm[-1] == len(perm)-1
    k = 6*h
    assert all(perm[j] == i for i, j in enumerate(perm))
    demand = [v-1 for v in reversed(perm[k+1:-1])]
    assert sorted(demand) == list(range(k))
    assert all(c%3 == 1 for c in demand[1::3])
    layers, vertical = [[], []], []
    for a, c, b in zip(demand[::3], demand[1::3], demand[2::3]):
        for p in (a, b):
            i, j = sorted((p//3, c//3))
            if i%2 == j%2:
                layers[i%2].append((i//2, j//2))
            else:
                assert i%2 == 0 and j == i+1
                vertical.append(i//2)
    assert sorted(vertical) == list(range(h)) and sorted(layers[0]) == sorted(layers[1])
    centers = [[6*i+3*t+2 for i in range(h)] for t in (0, 1)]
    return sorted(layers[0]), centers + [[perm[i] for i in part] for part in centers]


def normalize(edges, bits):
    """Use the ordering of the cubic construction to restore all even cycles.

    Vertices are listed by ring, in matching pairs. Even/odd parity records
    the supplied normalized cut. Within a ring the required encoded shift is
    therefore a constant relative to this reference. No equations are read.
    """
    # Pair swaps preserve the set of the first 14 vertices. It induces
    # 14 cycle edges and three chords, or a path and just one chord.
    first = sum(j < 14 for i, j in edges)
    assert first in (14, 17)
    width, per_eq, per_block = (14, 152, 8) if first == 17 else (26, 144, 12)
    m, rem = divmod(len(bits), per_eq)
    assert not rem and m > 0
    adj = adjacency(edges, len(bits))
    assert all(len(nb) == 3 for nb in adj)
    blocks = (8 if width == 14 else 4)*m
    border = width*blocks
    group = [set() for _ in range(blocks)]
    votes = []
    for r in range(blocks):
        terminals = []
        for i in range(width*r, width*(r+1)):
            if sum(j//width == r for j in adj[i]) == 2:
                terminals.append(i)
            for j in adj[i]:
                if j < border and j//width != r:
                    group[r].add(j//width)
        assert len(terminals) == per_block
        votes.append(int(sum(bits[i] ^ (i%2) for i in terminals) > per_block//2))
    out = [None]*len(bits)

    def paint(ring, shift):
        for i in ring:
            out[i] = shift ^ (i%2)

    # Connected components on the blocks are exactly the variables.
    seen = set()
    for root in range(blocks):
        if root in seen:
            continue
        component, stack = {root}, [root]
        while stack:
            for other in group[stack.pop()]:
                if other not in component:
                    component.add(other)
                    stack.append(other)
        seen.update(component)
        shift = int(2*sum(votes[r] for r in component) > len(component))
        for r in component:
            paint(range(width*r, width*(r+1)), shift)
    for base in range(border, len(bits), 40):
        for start in range(base+16, base+40, 6):
            row = range(start, start+6)
            requests = [1 ^ (i%2) ^ out[j] for i in row for j in adj[i] if j < border]
            assert len(requests) == 2 and requests[0] == requests[1]
            paint(row, requests[0])
        for start in range(base, base+16, 4):
            column = range(start, start+4)
            requests = [1 ^ (i%2) ^ out[j] for i in column for j in adj[i]
                        if j not in column]
            assert len(requests) == 4
            paint(column, int(sum(requests) > 2))
    assert cut(edges, out) >= cut(edges, bits)
    return out


def lift(bits):
    """The restricted string, in supply order and including the fixed ends."""
    assert all(a != b for a, b in zip(bits[::2], bits[1::2]))
    first = [x for b in bits for x in (b, 1-b) for _ in range(3)]
    return [first[0]] + first + [1-x for x in reversed(first)] + [1-first[0]]


def round_paths(perm, distance):
    """Return a restricted string whose gain dominates a feasible table's gain."""
    edges, centers = read_prism(perm)
    labels = max(centers, key=lambda c: score(edges, lambda i, j: distance(c[i], c[j])))
    baseline = [i%2 for i in range(len(labels))]
    bits = round_table(edges, baseline, lambda i, j: distance(labels[i], labels[j]))
    result = lift(normalize(edges, bits))
    old = list(zip(range(len(perm)-1), range(1, len(perm))))
    new = list(zip(perm, perm[1:]))
    assert cut(new, result)-cut(old, result) >= score(new, distance)-score(old, distance)
    return result


def transition_witness(perm):
    """One-third guarantee for any two path orders, with natural supply.

    Return a binary string, its gain and the common upper bound q. No metric
    table, special permutation structure or starting cut is needed.
    """
    n = len(perm)
    if sorted(perm) != list(range(n)):
        raise ValueError("Expected a permutation of 0,...,n-1.")
    natural = {(i, i+1) for i in range(n-1)}
    target = {tuple(sorted(pair)) for pair in zip(perm, perm[1:])}
    group, phase = [0]*n, [0]*n
    index, length, last = -1, 0, None
    for i in perm:
        if length in (0, 3) or abs(i-last) == 1:
            index += 1
            length = 0
        group[i], phase[i] = index, length%2
        length += 1
        last = i
    # A signed edge between blocks has expectation zero in the doubled
    # objective until its last block is fixed. Only these edges affect a choice.
    due = [[] for _ in range(index+1)]
    for sign, edges in [(1, target-natural), (-1, natural-target)]:
        for i, j in edges:
            a, b = sorted((group[i], group[j]))
            if a != b:
                due[b].append((sign, a, phase[i]^phase[j]))
    flip = []
    for row in due:
        advantage = sum(sign*(2*(phase_diff ^ flip[a])-1) for sign, a, phase_diff in row)
        flip.append(int(advantage < 0))
    result = [phase[i] ^ flip[group[i]] for i in range(n)]
    gain = cut(target, result)-cut(natural, result)
    q = len(target-natural)
    assert q <= 3*gain and gain <= q
    return result, gain, q
