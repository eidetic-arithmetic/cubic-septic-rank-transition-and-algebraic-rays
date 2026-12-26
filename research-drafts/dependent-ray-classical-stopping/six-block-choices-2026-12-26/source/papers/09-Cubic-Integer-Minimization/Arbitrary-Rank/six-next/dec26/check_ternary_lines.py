"""Exact finite checks for ternary-lines.md.

Count the cubic coefficients with arbitrary exceptional weights, check
the row identities giving (4), and audit every kernel of the finite
three-dimensional pullback test. The dimension argument is in the text.
"""

from fractions import Fraction
from itertools import combinations, permutations, product


def vectors(s):
    return list(product(range(3), repeat=s))


def dot(g, x):
    return sum(a*b for a, b in zip(g, x)) % 3


def third(i, j):
    return tuple((-a-b) % 3 for a, b in zip(i, j))


def weight_test():
    labels = vectors(4)
    blocks = [g for g in labels if g < third(g, (0,)*4)]
    special = [g for g in blocks if g[:2] == (0, 0)]
    weights = {g: t+3 if g in special else 2 for t, g in enumerate(blocks)}
    orthogonal = [i for i in labels if i[2:] == (0, 0)]
    for i, j in combinations(orthogonal, 2):
        for k in labels:
            if k in (i, j):
                continue
            c = sum(weights[g] for g in blocks
                    if len({dot(g, p) for p in (i, j, k)}) == 3)
            assert c == (54 if k == third(i, j) else 18)


def rank(rows):
    pivots = {}
    for raw in rows:
        row = list(map(Fraction, raw))
        for j in range(len(row)):
            if row[j] == 0:
                continue
            if j not in pivots:
                pivots[j] = [x/row[j] for x in row]
                break
            row = [x-row[j]*y for x, y in zip(row, pivots[j])]
    return len(pivots)


def identities():
    pairs = list(permutations(range(3), 2))

    def form(*terms):
        return [sum(c for c, i, j in terms if (i, j) == pair) for pair in pairs]

    relations = []
    claims = []
    for i, j, k in permutations(range(3)):
        relations.append(form((2, k, i), (-2, k, j), (-1, j, i), (1, i, j)))
        claims.append(form((1, i, j), (1, j, i), (-1, j, k), (-1, k, j)))
        claims.append(form((2, i, k), (-2, j, k), (-1, i, j), (1, j, i)))
    assert rank(relations) == rank(relations + claims) == 3


def kernels():
    labels = vectors(3)
    lines = [(i, j, third(i, j)) for i, j in combinations(labels, 2)
             if j < third(i, j)]
    assert len(lines) == 117
    zero = (0,)*3
    seen = set()
    for rows in product(labels, repeat=3):
        kernel = tuple(i for i in labels if all(dot(g, i) == 0 for g in rows))
        if kernel in seen:
            continue
        seen.add(kernel)
        image = {i: tuple(dot(g, i) for g in rows) for i in labels}
        for i, j, k in lines:
            assert third(image[i], image[j]) == image[k]
            assert len({image[i], image[j], image[k]}) in (1, 3)
            for position in range(3):
                matches = [(u, v) for u, v in product(range(3), repeat=2)
                           if (position+u+v) % 3 == 0]
                assert all(len(set(column)) == 3 for column in zip(*matches))
    assert len(seen) == 28 and (zero,) in seen

    a, b, c = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

    def subtract(i, j):
        return third(third(i, zero), j)

    left = third(third(a, b), third(c, zero))
    right = third(third(subtract(a, b), zero), third(subtract(c, b), zero))
    assert left == right == (1, 1, 1)


if __name__ == "__main__":
    weight_test()
    identities()
    kernels()
    print("Cubic weights, line identities, 28 kernels and all 117 lines verified.")
