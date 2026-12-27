"""Finite checks for late-stars.md, run with leancap-run python3 -B.

No height theorem or existence of late visits is tested here.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def frame_checks():
    rng = Random(207)
    cases = 0
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for n in (4, 6, 8, 10):
        m, width = n-1, 2*n-1
        raw = [[1]*j+[-j]+[0]*(width-j-1) for j in range(1, width)]
        # A rational reflection fixing the constant vector.
        a = list(range(1-n, n))
        basis = [[x - F(2*dot(a, u)*y, dot(a, a)) for x, y in zip(u, a)]
                 for u in raw]
        assert all(sum(u) == 0 for u in basis)
        assert all(dot(u, v) == 0 for u, v in combinations(basis, 2))
        edges = list(permutations(range(n), 2))
        u = {}
        for i, j in edges:
            k = 2*min(i, j) if max(i, j) == m else i+j
            u[i, j] = basis[2*(k % m) + (i > j)]
        xi = {e: F(rng.choice((-1, 1))*rng.randint(1, 37),
                   rng.randint(1, 27)) for e in edges}
        for equal in (True, False):
            c = [[F(0)]*width for _ in range(n)]
            for i, j in edges:
                v, w = u[i, j], u[j, i]
                value = (-F(primes[i], 9*primes[j])*dot(w, w)
                         * xi[j, i]**2/xi[i, j])
                shift = 0 if equal else F(i+2*j+3, 7)
                for h, t in [(i, value+shift), (j, value-shift)]:
                    c[h] = [x + t*b/dot(v, v) for x, b in zip(c[h], v)]
            assert all(sum(row) == 0 for row in c)
            for i, j in edges:
                v, w = u[i, j], u[j, i]
                coeff = -F(9*primes[j], primes[i])*xi[i, j]/dot(w, w)
                assert xi[j, i]**2 == coeff*(dot(c[i], v)+dot(c[j], v))/2
                if equal:
                    assert xi[j, i]**2 == coeff*dot(c[i], v)
                cases += 1
    return cases


def peeling():
    cases = 0
    for n in range(2, 7):
        for a in range(1, n):
            edges = [(i, j) for i, j in combinations(range(n), 2) if i < a]
            assert len(edges) == comb(n, 2)-comb(n-a, 2)
            for code in range(1 << len(edges)):
                deg = [0]*n
                for h, (i, j) in enumerate(edges):
                    if code >> h & 1:
                        deg[i] += 1
                        deg[j] += 1
                assert max(deg[a:]) <= a
                assert not code or any(1 <= d <= a for d in deg)
                cases += 1
    return cases


def squares():
    # q_i^2 = L_i(q), including coupled systems and examples of equality.
    count = 0
    for size in (1, 2, 3):
        rng = Random(326)
        points = list(product(range(-2, 3), repeat=size))
        for _ in range(160):
            forms = [[rng.randint(-2, 2) for j in range(size+1)]
                     for i in range(size)]
            solutions = [pt for pt in points
                         if all(q*q == dot(row, (1, *pt))
                                for q, row in zip(pt, forms))]
            assert len(solutions) <= 2**size
            count += 1
        assert sum(all(x*x == 1 for x in p) for p in points) == 2**size
    return count


def labels():
    count = 0
    for n in range(2, 30):
        for i in range(n):
            labels = {tuple([0]*n)}
            for j in range(n):
                if i == j:
                    continue
                for s in (1, -1):
                    labels.add(tuple(s*((i == k)-(j == k)) % 3 for k in range(n)))
            assert len(labels) == 2*n-1
            count += len(labels)
    return count


if __name__ == "__main__":
    print("Edge-scale square identities", frame_checks())
    print("Erased supports", peeling())
    print("Coupled square systems", squares())
    print("Distinct row labels", labels())
