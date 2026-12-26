"""Check the generic offset determinant on one actual dense block system.

Reduce all four independent prime generators to 1 modulo 1009. The
conjugate basis then becomes a Fourier matrix over the residue field.
A rational Q with Q(d)=0 is specified by the integer coefficients q_ab
of the basis in dense-projections.md. No approximation of the real
radicals is used.
"""

from itertools import combinations, combinations_with_replacement, count, product
from math import isqrt
from random import Random

P = 1009
labels = list(product(range(3), repeat=4))
N = len(labels)
index = {label: i for i, label in enumerate(labels)}
zero = (0, 0, 0, 0)
blocks = [g for g in labels if g < tuple(-t % 3 for t in g)]
assert N == 81 and len(blocks) == 40


def primes():
    for k in count(2):
        q = k*P + 1
        if all(q % j for j in range(2, isqrt(q)+1)):
            yield q


def add(i, j):
    return index[tuple((a+b) % 3 for a, b in zip(labels[i], labels[j]))]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b)) % 3


def rank(rows):
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            value = row[j]
            if not value:
                continue
            if j not in pivots:
                pivots[j] = [(x*pow(value, -1, P)) % P for x in row]
                if len(pivots) == len(row):
                    return len(pivots)
                break
            row = [(x-value*y) % P for x, y in zip(row, pivots[j])]
    return len(pivots)


def example():
    omega = next(x for x in range(2, P) if pow(x, 3, P) == 1)
    direction = [[pow(omega, dot(a, b), P) for a in labels] for b in labels]
    # Q is the sum of q_ab (X_a X_b - c_ab X_0 X_{a+b}).
    # Each c_ab reduces to one. Use its symmetric gradient matrix.
    rng = Random(20261226)
    Q = [[0]*N for _ in labels]
    for a, b in combinations_with_replacement(range(1, N), 2):
        q = rng.randrange(1, P)
        Q[a][b] += q
        Q[b][a] += q
        Q[0][add(a, b)] -= q
        Q[add(a, b)][0] -= q
    gradients = [[sum(a*b for a, b in zip(row, d)) % P for row in Q]
                 for d in direction]
    offsets = []
    for k, d in enumerate(direction):
        g = gradients[k]
        assert sum(x*y for x, y in zip(d, g)) % P == 0
        a = [0]*N
        for b in blocks:
            i = index[b]
            j = add(i, i)
            # The two-by-two norm Hessian at this mark.
            C, D = 6*d[i], 6*d[j]
            inv = pow(C*D-9, -1, P)
            a[i] = -inv*(D*g[i]+3*g[j]) % P
            a[j] = -inv*(3*g[i]+C*g[j]) % P
            assert (C*a[i]-3*a[j]+g[i]) % P == 0
            assert (D*a[j]-3*a[i]+g[j]) % P == 0
        u = [sum(aa*pow(bb, -1, P) for aa, bb in zip(a, dd))*pow(N, -1, P) % P
             for dd in direction]
        assert sum(u) % P == 0
        offsets.append(u)

    for i, j in combinations(range(N), 2):
        rows = ([u[i]**a * u[j]**b % P for a, b in product(range(3), repeat=2)]
                for k, u in enumerate(offsets) if k != i and k != j)
        assert rank(rows) == 9


if __name__ == "__main__":
    stream = primes()
    generators = [next(stream) for _ in range(4)]
    example()
    print("Every one of the 3240 pair systems has rank 9 for prime generators", generators)
