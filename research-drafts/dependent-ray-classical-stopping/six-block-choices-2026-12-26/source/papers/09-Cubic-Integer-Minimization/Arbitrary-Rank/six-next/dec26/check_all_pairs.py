"""Exact identities for all-pairs.md. Run with python3 -B and SymPy."""

from collections import defaultdict
from itertools import combinations

import sympy as S


def signed_coefficients(n):
    """At arbitrary small n check all signed edge and triple coefficients."""
    indices = [i for i in range(-n, n + 1) if i]
    w = [None] + list(S.symbols(f"w1:{n + 1}"))
    d = [None] + list(S.symbols(f"d1:{n + 1}"))

    def degree(*args):
        return tuple((args.count(i) - args.count(-i)) % 3 for i in range(1, n + 1))

    def edge(i, j):
        if abs(i) > abs(j):
            return -edge(-j, -i)
        return S.Symbol(f"x({i},{j})")

    def weight(i):
        return w[abs(i)]

    def offset(i):
        return d[i] if i > 0 else -d[-i]

    def others(*args):
        return [j for j in indices if abs(j) not in map(abs, args)]

    parts = defaultdict(int)
    for i in indices:
        for j in others(i):
            parts[degree(i, -j)] += offset(i) * edge(i, j)
            for k in others(i):
                parts[degree(i, -j, i, -k)] += weight(i) * edge(i, j) * edge(i, k)
                if i > 0:
                    parts[degree(-j, -k)] -= weight(i) * edge(i, j) * edge(-i, k)

    for i in indices:
        for j in others(i):
            value = ((weight(i) + weight(j)) * edge(i, j)**2
                     + (offset(i) + offset(j)) * edge(j, i)
                     + sum(weight(k) * edge(j, k) * edge(k, i)
                           for k in others(i, j)))
            assert S.expand(parts[degree(j, -i)] - value) == 0
    for i, j, k in combinations(indices, 3):
        if len({abs(i), abs(j), abs(k)}) != 3:
            continue
        value = 2 * sum(weight(a) * edge(a, b) * edge(a, c)
                        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)))
        assert S.expand(parts[degree(-i, -j, -k)] - value) == 0


def triangle():
    u, v = S.symbols("u0:3"), S.symbols("v0:3")
    D = [a*b for a, b in zip(u, v)]
    F = [a**3 - b**3 for a, b in zip(u, v)]
    sums = [a**3 + b**3 for a, b in zip(u, v)]

    def edge(i, j):
        return (v[i]*v[j]**2 - u[i]**2*u[j]) / (D[i] - D[j])

    x, y = edge(0, 1), edge(1, 0)
    alpha = (sums[0] - sums[1]) / (D[0] - D[1])
    beta = sums[0] - alpha*D[0]
    T = (F[0] + F[1]) / (D[0] - D[1])
    delta = F[0] - T*D[0]
    for expr in [
        v[0]*x + v[1]*y + u[0]*u[1],
        u[1]*x + u[0]*y + v[0]*v[1],
        x**3 + y**3 - alpha*x*y - beta,
        x**3 - y**3 - T*x*y - delta,
        u[0]*x*v[1] - v[0]*y*u[1] - delta,
        x*y - (alpha**2 - T**2)/4 + D[0] + D[1],
    ]:
        assert S.cancel(expr) == 0

    lhs = sum(edge(i, j) * edge(i, k)
              for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)))
    vandermonde = S.prod(D[i] - D[j] for i, j in combinations(range(3), 2))
    determinant = S.det(S.Matrix([sums, D, [1, 1, 1]]))
    assert S.cancel(lhs * vandermonde - S.prod(u) * determinant) == 0


def slopes():
    A, B, C, x, y, z, alpha = S.symbols("A B C x y z alpha")
    T, U, V = (x+y)/(A-B), (x+z)/(A-C), (y+z)/(B-C)
    D12, D13 = (alpha**2-T**2)/4-A-B, (alpha**2-U**2)/4-A-C
    F12, F13 = x + T*(D12-A), x + U*(D13-A)
    lhs = 4*(A-B)**2*(A-C)**2*(B-C) * (F12 + F13 - (T+V-U)*(D12-D13))
    factor = 2*A*x + A*y + A*z - B*x - B*z - C*x - C*y
    rhs = factor * sum((b-c)*(-4*a**3 + alpha**2*a**2 - f**2)
                       for a, b, c, f in [(A,B,C,x), (B,C,A,y), (C,A,B,z)])
    assert S.cancel(lhs - rhs) == 0

    t, delta, beta, D = S.symbols("t delta beta D")
    cubic = 4*D**3 + (t*D + delta)**2 - (alpha*D + beta)**2
    reciprocal_sum = (-S.diff(cubic, D)/cubic).subs(D, 0)
    assert S.cancel((2*t + delta*reciprocal_sum) * (delta**2-beta**2)
                    - 2*beta*(alpha*delta-t*beta)) == 0


if __name__ == "__main__":
    for n in range(3, 7):
        signed_coefficients(n)
    triangle()
    slopes()
    print("Signed coefficients for 3 to 6 pairs, cubic, chord, cocycle and reciprocal identities passed.")
