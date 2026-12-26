"""Exact coefficient and minor checks for cartesian-obstruction.md."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations
from random import Random

from sympy import Matrix, eye, zeros

from check_orthant_hardness import label, primes, rank, reduce_label


def determinant(a):
    """Fraction-free elimination, used on integer submatrices."""
    a = [row[:] for row in a]
    previous, sign = 1, 1
    for j in range(len(a)-1):
        if a[j][j] == 0:
            k = next((k for k in range(j+1, len(a)) if a[k][j]), None)
            if k is None:
                return 0
            a[j], a[k] = a[k], a[j]
            sign *= -1
        for k in range(j+1, len(a)):
            for l in range(j+1, len(a)):
                a[k][l] = (a[k][l]*a[j][j] - a[k][j]*a[j][l]) // previous
        previous = a[j][j]
    return sign*a[-1][-1]


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def lists(t):
    rng = Random(20261227)
    z = zeros(t)
    for i, j in combinations(range(t-1), 2):
        z[i, j] = rng.randrange(-20, 21)
        z[j, i] = -z[i, j]
    for i in range(t-1):
        z[i, t-1] = -sum(z[i, :])
        z[t-1, i] = -z[i, t-1]
    helmert = Matrix(t, t-1, lambda i, j: 1 if i <= j else -j-1 if i == j+1 else 0)
    mat = (eye(t)+z).det()*(eye(t)-z)*(eye(t)+z).inv()*helmert
    assert all(x.is_Integer for x in mat)
    u = [[int(a) for a in col] for col in mat.T.tolist()]
    assert all(sum(col) == 0 for col in u)
    assert all(dot(a, b) == 0 for a, b in combinations(u, 2))
    count = 0
    for size in range(1, t):
        for rows in combinations(range(t), size):
            for columns in combinations(u, size):
                assert determinant([[col[i] for col in columns] for i in rows])
                count += 1
    return u, count


def verify():
    n, t = 4, 7
    cols, count = lists(t)
    u = {}
    for i, j in permutations(range(n), 2):
        # The last index represents infinity.
        color = i if j == n-1 else j if i == n-1 else (i+j)*pow(2, -1, n-1) % (n-1)
        u[i, j] = cols[2*color + int(i > j)]
    for i in range(n):
        assert len({tuple(v) for e, v in u.items() if i in e}) == t-1

    stream = primes()
    pi, rho = [next(stream) for _ in range(n)], [next(stream) for _ in range(t)]
    columns = [(p, q) for p in pi for q in rho]
    assert rank(columns) == n+t-1
    signed = set(columns) | {label(a, a) for a in columns}
    assert len(signed) == 2*n*t
    for a, b in combinations(columns, 2):
        assert label(a, b) not in signed and label(a, b, b) not in signed

    scale = {(i, j): 1+5*i+2*j for i, j in u}
    c = [[Q(0)]*t for _ in range(n)]
    for (i, j), v in u.items():
        rev = u[j, i]
        vdot = -Q(scale[j, i]**2*dot(rev, rev)*pi[i], 9*scale[i, j]*pi[j])
        for k in range(t):
            c[i][k] += vdot*v[k]/dot(v, v)
            c[j][k] += vdot*v[k]/dot(v, v)
    quad, drift, slots = defaultdict(Q), defaultdict(Q), defaultdict(list)
    for (i, j), v in u.items():
        for k in range(t):
            a, b = (pi[i], rho[k]), (pi[j], rho[k])
            key, den = reduce_label(a, b, b)
            value = Q(scale[i, j]*v[k]*pi[j]*rho[k], den)
            quad[key] += value
            slots[i, k].append((1, key, value))
            slots[j, k].append((2, key, value))
    for (i, k), entries in slots.items():
        assert len(entries) == 2*(n-1)
        for power, key, x in entries:
            drift[key] += c[i][k]*x
            for other, key2, y in entries:
                result, den = reduce_label(key, key2)
                drift[result] += x*y/(9*den*(1 if power == other else 2))
    assert not any(quad.values()) and not any(drift.values())
    return count


if __name__ == "__main__":
    count = verify()
    for d in range(1, 1001):
        n, b = (30*d)**2, 6*d
        assert n-2*b > max(8*b, 4*b*b+2)
    print(f"Checked {count} minors, the colored lists, distance, rank,"
          " cancellation of all radical labels and parameter counts.")
