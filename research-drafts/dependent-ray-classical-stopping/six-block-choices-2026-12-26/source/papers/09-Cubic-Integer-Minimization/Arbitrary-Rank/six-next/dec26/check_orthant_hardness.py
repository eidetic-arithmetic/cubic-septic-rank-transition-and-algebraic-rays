"""Exact finite checks for orthant-hardness.md. Python standard library only."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, count, product
from math import isqrt, prod


def primes():
    for p in count(5, 2):
        if all(p % d for d in range(3, isqrt(p)+1, 2)):
            yield p


# A tuple of primes encodes the product of their inverse cube roots.
def reduce_label(*factors):
    multiplicities = Counter(t for label in factors for t in label)
    denominator = prod(p**(m//3) for p, m in multiplicities.items())
    label = tuple(p for p in sorted(multiplicities)
                  for _ in range(multiplicities[p] % 3))
    return label, denominator


def label(*factors):
    return reduce_label(*factors)[0]


def rank(labels):
    pivots = {}
    for a in labels:
        row = dict(Counter(a))
        while row:
            p = max(row)
            if p not in pivots:
                pivots[p] = {q: (c*row[p]) % 3 for q, c in row.items()}
                break
            old = pivots[p]
            row = {q: (row.get(q, 0) - row[p]*old.get(q, 0)) % 3
                   for q in row.keys() | old.keys()}
            row = {q: c for q, c in row.items() if c}
    return len(pivots)


def check(weights, edges):
    stream = primes()
    n = len(weights)
    vertex = [(next(stream),) for _ in weights]
    J = 2*max(weights) + 1
    labels = list(vertex)
    neighbors = [[] for _ in vertex]
    corrections = []
    # Each tuple specifies two blocks and the coefficients on yy and zz.
    mixed = []
    for i, j in edges:
        neighbors[i].append(j)
        neighbors[j].append(i)
        a = (next(stream),)
        b = label(vertex[i], vertex[j], a, a)
        labels.extend((a, b))
        mixed.extend([(vertex[i], vertex[j], J, 0), (a, b, -J*a[0], 0)])
        corrections.append((label(vertex[i], vertex[j]), 2, 4))
    for i, adj in enumerate(neighbors):
        assert 1 <= len(adj) <= 3
        for j, k in combinations(adj, 2):
            corrections.append((label(vertex[i], vertex[i], vertex[j], vertex[k]), 1, 2))

    S = 8*J*max(prod(a) for a in labels) + 1
    groups = []
    for c, _, _ in corrections:
        h = (next(stream),)
        pp = [c, (next(stream),), (next(stream),)]
        for i, p in enumerate(pp):
            other = label(h, p, p)
            labels.extend((p, other))
            common, L = reduce_label(p, other)
            assert common == h
            groups.append((h[0], p, other, L, i))
    K = max(16*rho*L**2+1 for rho, _, _, L, _ in groups)
    translation = defaultdict(Q)
    ell = Q(0)
    for rho, p, other, L, i in groups:
        u = Q(rho*(1, 1, -2)[i], K)
        v = Q(rho*(1, -2, 1)[i], K)
        translation[p] = Q(4*(-rho-2, rho-1, 0)[i], 9*K)
        if i == 0:
            ell -= Q(2*rho*S, 3*K**2)
        assert 2*max(abs(translation[p]), abs(u*L), abs(v*L**2)) <= 1
        mixed.append((p, other, S*u*L, S*v*L**2))
    r = len(labels)
    assert len({min(a, label(a, a)) for a in labels}) == r
    assert 2*rank(labels) == r+n and r <= 31*n
    counts = Counter(a for pair in mixed for a in pair[:2])
    assert set(counts) == set(labels) and max(counts.values()) <= 3

    # Evaluate the quadratic and the full completed-square correction as
    # radical sums, grouping each monomial by its ternary label.
    quad = defaultdict(Q)
    drift = defaultdict(Q)
    drift[()] = ell
    slots = defaultdict(list)
    for a, b, y, z in mixed:
        for exponent, coeff in ((1, y), (2, z)):
            if not coeff:
                continue
            key, den = reduce_label(a*exponent, b*exponent)
            quad[key] += Q(coeff, den)
            for block in (a, b):
                slots[block].append((exponent, key, Q(coeff, den)))
    for block, entries in slots.items():
        for e, key, reading in entries:
            drift[key] -= translation[block]*reading
            for f, other, value in entries:
                new, den = reduce_label(key, other)
                drift[new] -= reading*value / (9*S*den*(1 if e == f else 2))
    for c, exponent, factor in corrections:
        key, den = reduce_label(c*exponent)
        drift[key] += Q(factor*J**2, 9*S*den)
    assert not any(quad.values()) and not any(drift.values())

    # The estimate below overcounts the coefficients after replacing each
    # c_i by a formal variable of size one.
    A = 100 * r * S * max(prod(a) for a in labels)**2
    B = 1000*A**2 + 1
    assert B**3 > 16*A*(1+20*A)**3
    multiplier = 3**6 * K**3 * S**2 * B**2
    assert multiplier % 2 == 1
    for block in labels:
        b = translation[block]
        assert (multiplier * S * b**3).denominator == 1
    for _, _, y, z in mixed:
        assert all(Q(multiplier*x).denominator == 1 for x in (y, z))
    assert (multiplier * ell).denominator == 1
    offset = [Q(S*prod(a)+w, 3*B*S*prod(a))
              for a, w in zip(vertex, weights)]
    for c, block in zip(offset, vertex):
        m = prod(block)
        assert (multiplier*3*S*m*c).denominator == 1
        assert (multiplier*3*S*m*m*c*c).denominator == 1

    def value(bits):
        total = J*sum(bits[i]*bits[j] for i, j in edges)
        for a, c, y in zip(vertex, offset, bits):
            total += S*prod(a)*(y**3 - 3*B*y*c)
        return multiplier*total

    best, winner = min((value(y), y) for y in product(range(3), repeat=n))
    independent = max(sum(w*z for w, z in zip(weights, y))
                      for y in product((0, 1), repeat=n)
                      if not any(y[i]*y[j] for i, j in edges))
    assert all(y in (0, 1) for y in winner)
    assert best == -multiplier*independent and best % 2 == independent % 2
    return r


if __name__ == "__main__":
    examples = [
        ([1, 1], [(0, 1)]),
        ([5, 3, 1], list(combinations(range(3), 2))),
        ([31, 24, 29, 33], list(combinations(range(4), 2))),
        ([9, 16, 7, 5, 4, 2], [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (1, 4)]),
    ]
    sizes = [check(w, e) for w, e in examples]
    print("Checked rank, support, radical cancellations, denominators, costs and parity for block counts", sizes)
