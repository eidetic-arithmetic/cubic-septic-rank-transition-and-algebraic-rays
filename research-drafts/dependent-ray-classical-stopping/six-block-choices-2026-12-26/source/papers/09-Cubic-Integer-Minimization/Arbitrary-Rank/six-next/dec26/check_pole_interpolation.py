"""Check the projected jet spaces directly on a rational curve over F_p.

Use all polynomials of degree <= mn divided by the mth power of
the mark polynomial. The target at a mark is its ternary phase.
The matrix uses ordinary Taylor coefficients, without factorials.
"""

from itertools import product
from math import comb
from random import Random


P = 1009
omega = next(a for a in range(2, P) if pow(a, 3, P) == 1)


def echelon(rows):
    pivots = {}
    for original in rows:
        row = original[:]
        for j in range(len(row)):
            x = row[j] % P
            if not x:
                continue
            if j not in pivots:
                inverse = pow(x, -1, P)
                pivots[j] = [y * inverse % P for y in row]
                break
            row = [(y - x * z) % P for y, z in zip(row, pivots[j])]
    return pivots


def kernel(rows):
    d = len(rows[0])
    pivots = echelon(rows)
    for j in range(d):
        if j in pivots:
            continue
        v = [0] * d
        v[j] = 1
        for i in sorted(pivots, reverse=True):
            v[i] = -sum(x * y for x, y in zip(pivots[i], v)) % P
        assert all(sum(x*y for x, y in zip(row, v)) % P == 0 for row in rows)
        yield v


def check(s, m, labels, expected_kernel):
    points = list(product(range(3), repeat=s))
    n = len(points)
    z = Random(s).sample(range(P), n)
    d = m*n + 1
    jets = [
        [[0 if j < h else comb(j, h)*pow(t, j-h, P) % P for j in range(d)]
         for h in range(2*m-1)] for t in z
    ]
    images = []
    for index in labels:
        rows = []
        for mark, block in zip(points, jets):
            target = pow(omega, mark[index], P)
            rows.extend(row + [(-target*x) % P for x in row] for row in block)
        pairs = list(kernel(rows))
        assert len(pairs) == n+2
        for v in pairs:
            images.extend([v[:d], v[d:]])
    deficiency = len(images)-len(echelon(images))
    assert deficiency == expected_kernel
    print(f"n={n}, m={m}, labels={len(labels)}, kernel dimension={deficiency}")


if __name__ == "__main__":
    check(2, 2, [0], 3)
    check(2, 3, [0], 0)
    check(2, 5, [0, 1], 0)
    check(3, 5, [0, 1], 0)
