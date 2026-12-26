"""Integer checks of the Fourier transformation and the regularized values."""

from itertools import combinations, product
from random import Random


def dot(g, v):
    return sum(x*y for x, y in zip(g, v)) % 3


def subtract(i, j):
    return tuple((x-y) % 3 for x, y in zip(i, j))


def third(i, j):
    return tuple((-x-y) % 3 for x, y in zip(i, j))


def check():
    labels = list(product(range(3), repeat=5))
    zero = (0,)*5
    W = {g for g in labels if g[1:] == (0,)*4}
    U = {v for v in labels if v[:3] == (0,)*3}
    reps = [g for g in labels if g < third(g, zero)]

    def pair(t):
        return 2 if t == 0 else -1

    u = {g: 7+pair(g[1])+2*pair(g[2]) for g in labels}
    actual = {g: 29 if g in W else u[g] for g in reps}
    T = {v: u[zero]+sum(u[g]*pair(dot(g, v)) for g in reps) for v in labels}
    support = {v for v in labels if T[v]}
    assert support & U == {zero} and len(support) == 5
    assert T[zero] == len(labels)*7
    phases = {g: {v: dot(g, v) for v in labels} for g in reps}
    rng = Random(20261226)
    values = {(i, l): rng.randrange(-30, 31)
              for i in sorted(U) for l in labels if i != l}

    def V(i):
        return sum(values[i, l] for l in labels if i != l)

    def Z(j, i):
        # Z_j(P_i) for j != i, or z_i when j == i.
        if i != j:
            assert T[subtract(j, i)] == 0
        return sum(T[subtract(j, l)]*values[i, l] for l in labels if l != i)

    def B(j, i):
        assert i != j
        return Z(j, i)+T[zero]*V(j)-Z(j, j)

    for i, j in combinations(sorted(U), 2):
        k = third(i, j)
        residual = 0
        for l in labels:
            coefficient = 27*sum(actual[g] for g in reps
                                 if len({phases[g][v] for v in (i, j, l)}) == 3)
            fourier = (T[zero]-T[subtract(i, j)]-T[subtract(i, l)]
                       -T[subtract(j, l)]+2*T[subtract(l, k)])
            assert coefficient == 3*fourier
            if l not in (i, j):
                residual += coefficient*(values[i, l]-values[j, l])
        assert residual == 3*(2*(B(k, i)-B(k, j))-B(j, i)+B(i, j))


if __name__ == "__main__":
    check()
    print("All 8748 cubic coefficients and 36 line residuals agree.")
