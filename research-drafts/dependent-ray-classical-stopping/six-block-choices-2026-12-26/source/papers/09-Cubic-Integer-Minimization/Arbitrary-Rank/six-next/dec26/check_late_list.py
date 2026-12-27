"""Finite arithmetic in the late list and its complexity consequences.

Run with leancap-run python3 -B check_late_list.py. The separation input
from the real-place theorem and the last height are analytic.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
from random import Random


def root_floor(a):
    lo, hi = 0, 1
    while hi ** 3 <= a:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 3 <= a:
            lo = mid
        else:
            hi = mid
    return lo


def rounded_slopes(m):
    den = 2 ** (4*m + 1)
    return [F(root_floor(den ** 3 // a), den) for a in (2, 4, 3, 9)]


def recover_projection():
    # A synthetic planted point using an arbitrary translated line.
    m, B = 4, 1
    d = rounded_slopes(m)
    points = [tuple(map(F, nums)) for nums in
              [(16, 12, 9, 11, 7), (32, 26, 20, 22, 15), (64, 50, 39, 44, 31)]]
    points += [(F(33, 2), F(27, 2), F(21, 2), F(23, 2), F(15, 2))]
    count = 0
    for target in points:
        a = [v - t*target[0] for t, v in zip(d, target[1:])]
        projections = set()
        # Use a tiny radius to check the mechanics even at small heights.
        radius = F(1, 2**12)
        for q in range(1, 2**(5*B)+1):
            for h in range((2**m)*q, (2**(3*m//2))*q+1):
                slots = []
                for t, b in zip(d, a):
                    z = t*h + b*q
                    v = round(z)
                    if abs(v-z) > radius*q:
                        break
                    slots.append(F(v, q))
                else:
                    projections.add((F(h, q), *slots))
                    count += 1
        assert projections == {target}
    return count


def margins():
    count = 0
    for B in range(2, 14):
        for c in range(1, 8):
            for m in range((c+8)*4*B, (c+8)*4*B+30):
                e = 3*m//2
                assert F(e, m) >= F(4, 3)
                assert e <= F(3*m, 2)
                assert e - 2*m <= -F(m, 2)
                assert -F(e, 6) >= -F(m, 4)
                assert F(2**e+1, 2**(4*m)) < F(2**(c*B), 2**(m//2))
                radius = F(2**(c*B+1), 2**(m//2))
                assert radius < F(1, 2**(2*B+2))
                assert (2*radius)**2 * 2**m <= 2**(2*(c+4)*B)
                count += 1
    return count


def rounding():
    rng = Random(20261227)
    count = 0
    for B in range(2, 70):
        D = 2**B
        for _ in range(20):
            a = rng.randrange(-D**4, D**4)
            b = rng.randrange(1, D+1)
            p = F(a, b)
            z = p + F(rng.randrange(-50, 51), 256*D**2)
            assert z.limit_denominator(D) == p
            count += 1
    return count


def basis(data):
    # Only need to test correctness of the independent classes, so recover
    # the final exponents directly by division against the coprime factors.
    values = set(data) - {1}
    while True:
        hit = next(((a, b, gcd(a, b)) for a in values for b in values
                    if a < b and gcd(a, b) > 1), None)
        if not hit:
            break
        size = prod(values)
        a, b, c = hit
        values.difference_update({a, b})
        values.update({a//c, b//c, c} - {1})
        assert 2*prod(values) <= size
    assert all(gcd(a, b) == 1 for a in values for b in values if a != b)
    rows = []
    for t in data:
        exps = []
        for a in sorted(values):
            e = 0
            while t % a == 0:
                e += 1
                t //= a
            if root_floor(a)**3 != a:
                exps.append(e % 3)
        assert t == 1
        rows.append(exps)
    return rows


def compare_classes():
    rng = Random(1329)
    count = 0
    for _ in range(20):
        data = [prod(p**rng.randrange(7) for p in (2, 3, 5, 7))
                for _ in range(4)]
        rows = basis(data)
        for a in product(range(3), repeat=4):
            z = prod(b**e for b, e in zip(data, a))
            assert (root_floor(z)**3 == z) == all(
                sum(x*y for x, y in zip(a, column)) % 3 == 0
                for column in zip(*rows))
            count += 1
    return count


def hardness():
    count = 0
    for n in range(1, 8):
        q = 2**n
        Q = 4*q+1
        for j in range(q):
            w = F(2*j, Q)
            assert 0 <= w < F(1, 2)
            for b in product(range(2), repeat=n):
                bits = sum(x*2**(n-1-i) for i, x in enumerate(b))
                f = Q**3*(w**3+bits)
                assert f.denominator == 1 and f < Q**3*q
                assert f//Q**3 == bits and f%2 == b[-1]
                count += 1
    return count


def advice():
    rng = Random(174)
    count = 0
    for B in range(2, 20):
        for _ in range(30):
            c = rng.randrange(1, 2**B)
            P = F(rng.randrange(-2**(100*B), 2**(100*B)), rng.randrange(1, 2**B))
            z = P.numerator // P.denominator
            h = (z % c) + P - z
            assert (P-h) % c == 0 and 0 <= h < c
            assert h.numerator < 2**(2*B) and h.denominator <= 2**B
            count += 1
    return count


if __name__ == "__main__":
    print("Projection lifts", recover_projection())
    print("Band margins", margins())
    print("Continued fractions", rounding())
    print("Cube class products", compare_classes())
    print("Translated Boolean costs", hardness())
    print("Advice residues", advice())
