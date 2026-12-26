"""Check the distance-four modification of the orthant reduction."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from check_orthant_hardness import label, primes, rank, reduce_label


def independent(weights, edges):
    return max((sum(w*y for w, y in zip(weights, bits)), bits)
               for bits in product((0, 1), repeat=len(weights))
               if not any(bits[i] and bits[j] for i, j in edges))


def verify(weights, old_edges):
    old_count = len(weights)
    added = 2*(max(weights)+1)
    before, _ = independent(weights, old_edges)
    edges = []
    weights = list(weights)
    for i, j in old_edges:
        a = len(weights)
        weights.extend([added, added])
        edges.extend([(i, a), (a, a+1), (a+1, j)])
    after, solution = independent(weights, edges)
    assert after == before + added*len(old_edges)
    assert sum(w*y for w, y in zip(weights[:old_count], solution)) == before

    stream = primes()
    vertices = [(next(stream),) for _ in weights]
    labels = list(vertices)
    J = 2*max(weights)+1
    neighbors = [[] for _ in weights]
    mixed, translates = [], {}
    # Use S = 1 to check the stationary equations, leaving out the
    # independent neutral groups checked in check_orthant_hardness.py.
    drift = defaultdict(Q)
    for i, j in edges:
        a, b = vertices[i], vertices[j]
        C = J*prod(a)*prod(b)
        mixed.append((a, b, C, 0))
        for x, y, z in [(1, -C, C), (2, 0, -C)]:
            q = next(stream)
            m = (q,)
            p = label(a, b, m, m)
            labels.extend((m, p))
            translates[m] = Q(4*(J+(x-1)*C), 9)
            mixed.append((m, p, q*y, q*q*z))
        drift[()] -= Q(2*J*C, 9)
        neighbors[i].append((j, C))
        neighbors[j].append((i, C))

    for i, adj in enumerate(neighbors):
        for (j, C), (l, D) in combinations(adj, 2):
            k = label(vertices[i], vertices[i], vertices[j], vertices[l])
            drift[k] += Q(2*C*D, 9)
            h = (next(stream),)
            for p in (k, (next(stream),), (next(stream),)):
                labels.extend((p, label(h, p, p)))

    slots = defaultdict(list)
    quadratic = defaultdict(Q)
    for a, b, y, z in mixed:
        for power, coeff in ((1, y), (2, z)):
            key, den = reduce_label(a*power, b*power)
            quadratic[key] += Q(coeff, den)
            for block in (a, b):
                slots[block].append((power, key, Q(coeff, den)))
    for block, entries in slots.items():
        for e, k, u in entries:
            drift[k] -= translates.get(block, 0)*u
            for f, l, v in entries:
                key, den = reduce_label(k, l)
                drift[key] -= u*v / (9*den*(1 if e == f else 2))
    assert not any(quadratic.values()) and not any(drift.values())

    r, s = len(labels), rank(labels)
    assert 2*s == r+len(weights) and 29*len(weights) >= 2*r and 2*r > 3*s
    signed = set(labels) | {label(a, a) for a in labels}
    assert () not in signed and len(signed) == 2*r
    for a, b in combinations(labels, 2):
        assert label(a, b) not in signed and label(a, b, b) not in signed
    return r, s


if __name__ == "__main__":
    samples = [
        ([1, 1], [(0, 1)]),
        ([7, 11, 3], list(combinations(range(3), 2))),
        ([16, 9, 24, 23], list(combinations(range(4), 2))),
    ]
    sizes = [verify(weights, edges) for weights, edges in samples]
    print("Checked subdivision, graph drift, distance four and ranks", sizes)
