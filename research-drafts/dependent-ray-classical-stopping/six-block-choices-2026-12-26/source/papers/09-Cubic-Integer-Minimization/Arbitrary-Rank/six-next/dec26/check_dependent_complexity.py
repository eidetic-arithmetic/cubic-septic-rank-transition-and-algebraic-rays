"""Finite checks for dependent-heights.md and dependent-complexity.md.

All arithmetic is exact. These checks use the stated block cubics directly.
They do not test an asymptotic height bound by numerical sampling.
"""

from fractions import Fraction as Q
from itertools import combinations, count, product
from math import isqrt


def primes():
    for p in count(5, 2):
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            yield p


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def norm(m, x, y, z):
    return x**3 + m * y**3 + m**2 * z**3 - 3 * m * x * y * z


def stationary_coefficient(rho, u, v, B, ell):
    """Read the coefficient of x in the translated cubics at the center.

    In normalized slots use 1,g,g^2 with g^3 = 1/rho. For one block
    N(x+a,x+b,x+c) has x coefficient 3(a^2+b^2+c^2-ab-bc-ca).
    This test does not use the formula for the completed minimum.
    """
    coefficient = [ell, Q(0), Q(0)]

    def add_product(scale, p, q):
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                k = i+j
                coefficient[k % 3] += Q(scale*a*b, rho**(k//3))

    for U, V, shift in zip(u, v, B):
        for h in (shift, Q(0)):
            a = (-h, 0, 0)
            b = (-h, Q(-2*U, 9), Q(-V, 9))
            c = (-h, Q(-U, 9), Q(-2*V, 9))
            for p, q in ((a, b), (b, c), (c, a)):
                add_product(3, p, p)
                add_product(-3, p, q)
            add_product(U, (0, 1, 0), b)
            add_product(V, (0, 0, 1), c)
            for i in range(3):
                assert 3*(2*b[i]-a[i]-c[i]) + (U if i == 1 else 0) == 0
                assert 3*(2*c[i]-a[i]-b[i]) + (V if i == 2 else 0) == 0
    assert coefficient == [0, 0, 0]


def triple(j, pi, rho):
    common = rho == 2
    t = j if common else 1
    u, v = (t, t, -2*t), (t, -2*t, t)
    B = [Q(4*t*b, 9*rho) for b in (-rho - 2, rho - 1, 0)]
    ell = Q(2, 9*rho) * dot(u, v)
    lam = 1 if common else 81*rho**2
    scale = Q(729, 2) if common else Q(1)
    P = lam * rho * pi[0]**2
    assert sum(u) == sum(v) == 0
    assert dot(B, u) == Q(-2, 9*rho) * dot(v, v)
    assert dot(B, v) == Q(-2, 9) * dot(u, u)
    assert ell == Q(-2*t*t, 3*rho)
    stationary_coefficient(rho, u, v, B, ell)
    # Coefficients from translating x by -B, before division by two.
    clear = 729 if common else lam
    assert (clear * ell).denominator == 1
    for b in B:
        assert (3*clear*b).denominator == (3*clear*b**2).denominator == 1

    def objective(x, slots):
        total = ell * x
        for i, (y, z, Y, Z) in enumerate(slots):
            m = pi[i]
            total += norm(m, x - B[i], y, z) + B[i]**3
            total += norm(rho*m**2, x, Y, Z)
            total += m*u[i]*y*Y + m**2*v[i]*z*Z
        return scale * lam * total

    for a in (0, 1, 7, 1024):
        slots = [(0, 0, a, 0)] + [(0, 0, 0, 0)] * 2
        assert objective(0, slots) == scale * P * a**3
        assert objective(6, [(2, 4, a, 8)] * 3).denominator == 1
    return P, list(zip(u, v))


def parity_bits(values):
    return [1 - (sum(values[i] for i in indices) % 2)
            for k in (1, 2, 3) for indices in combinations(range(3), k)]


def spacing(w, P, D, odd):
    lo, hi = 0, D*w+1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if P * mid**3 <= w * D**3:
            lo = mid
        else:
            hi = mid
    s = lo - (lo - odd) % 2
    assert s > 0 and P * s**3 <= w * D**3 < P * (s+2)**3
    return s


def reduction(cnf, common, exact):
    t = max(abs(i) for clause in cnf for i in clause)
    A = 2**t if exact else t+1
    weights = ([2**i for i in reversed(range(t))] if exact else [1]*t)
    weights += [A] * (7*len(cnf))
    N = len(weights)
    stream = primes()
    costs, pairs = [], set()
    for j in range(1, N+1):
        pi = [next(stream) for _ in range(3)]
        P, coeffs = triple(j, pi, 2 if common else next(stream))
        costs.append(P)
        pairs.update(coeffs)
    if common:
        assert len(pairs) == 3*N
    D = 48 * N * max(costs) * max(weights)
    s = [spacing(w, P, D, int(exact and i == t-1))
         for i, (w, P) in enumerate(zip(weights, costs, strict=True))]
    actual = [P * a**3 for a, P in zip(s, costs, strict=True)]
    for w, y in zip(weights, actual, strict=True):
        assert 0 <= w - Q(y, D**3) <= Q(1, 8*N)
    solutions = []
    for truth in product((0, 1), repeat=t):
        b = [1-x for x in truth]
        bits = list(b)
        false = 0
        for clause in cnf:
            v = [truth[i-1] if i > 0 else b[-i-1] for i in clause]
            false += int(not any(v))
            bits.extend(parity_bits(v))
        weight = dot(weights, bits)
        assert weight == A * (3*len(cnf) + 4*false) + dot(weights[:t], b)
        value = Q(dot(actual, bits), D**3)
        assert 0 <= weight - value <= Q(1, 8)
        if exact:
            G = (Q(729, 2) if common else 1) * dot(actual, bits)
            assert G.denominator == 1 and G % 2 == b[-1]
        else:
            threshold = 3 * len(cnf) * A + t + Q(1, 2)
            assert (value < threshold) == (value <= threshold) == (false == 0)
        solutions.append((value, weight, false, tuple(b)))
    value, weight, false, b = min(solutions)
    assert round(value) == min(row[1] for row in solutions)
    if exact:
        assert (false, b) == min(row[2:] for row in solutions)
        assert weight % A == dot(weights[:t], b)
    return len(solutions)


def height_exponents():
    for k in range(2, 70):
        n = 2*k + 1
        e = Q(n-3, 2)
        assert Q(n+1, e) == Q(2*(k+1), k-1)
        if n == 13:
            assert (Q(n+1, e), Q(n-1, e)) == (Q(14, 5), Q(12, 5))
        if k % 2 == 0 and k >= 6:
            s = k // 2
            assert 4*(n-s) < 3*(n+1)
            for a in range(4, n-s+1):
                assert a - Q(n+1, e) * Q(a-3, 2) >= 0
                assert a-1 - Q(n-1, e) * Q(a-3, 2) >= 0


if __name__ == "__main__":
    for v in product((0, 1), repeat=3):
        assert sum(parity_bits(v)) == (3 if any(v) else 7)
    instances = [
        [(1, 1, 1), (-1, -1, -1)],
        [(1, -2, 3), (-1, -1, 2), (2, -3, 4)],
        [(-1, -2, -3), (-1, -4, -5), (2, 2, 2), (1, -2, -4)],
    ]
    total = sum(reduction(cnf, common, exact)
                for cnf, common, exact in product(instances, (False, True), (False, True)))
    height_exponents()
    print(f"Checked {total} assignments across 12 reductions, cubic coefficients,"
          " neutral equations, parity, rounding and projection exponents.")
