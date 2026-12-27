"""Exact checks for late-codes.md.

Run leancap-run python3 -B check_late_codes.py. These tests exercise the
arithmetic identities and overlapping windows, not the height theorem or
the uniform complexity bounds.
"""
from fractions import Fraction as F
from itertools import product
from math import floor


def via_reciprocal(v):
    n, d = v.numerator, v.denominator
    k = max(abs(n), d).bit_length() + 1
    shift = 2 ** k if n < 0 else 0
    n += d * shift
    k = max(n, d).bit_length() + 1
    j = (2*d - 1).bit_length()
    z = F(1, 2**j)
    for _ in range((2*k + 5).bit_length()):
        z *= 2 - 2*d*z
    assert z.denominator.bit_count() == 1
    assert abs((2*n + 1) * (z - F(1, 2*d))) < F(1, 2**(k+3))
    return floor((2*n+1)*z) - shift


def residue(v, p):
    q = 2 ** p.bit_length()
    a, d = floor(q*v) % q, floor(q*v/p) % q
    t = (a - p*d) % q
    assert t < p
    r, rem = divmod(p*d + t - a, q)
    assert rem == 0 and 0 <= r < p
    assert r == floor(v) % p
    return r


def floor_tests():
    n = 0
    for a, b in product(range(-30, 31), range(1, 15)):
        v = F(a, b)
        assert via_reciprocal(v) == floor(v)
        for p in range(1, 24):
            residue(v, p)
            n += 1
    for k in (40, 103, 1000):
        for v in (F(2**k-1, 2**k), F(-2**(2*k)-1, 2**k)):
            assert via_reciprocal(v) == floor(v)
    return n


# Coefficient triples in Z[cuberoot(2)] and its rational extension.
one = (1, 0, 0)
lam = (-1, 1, 0)
inv = (1, 1, 1)


def mul(x, y):
    z = [0]*3
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[(i+j)%3] += (2 if i+j >= 3 else 1) * a * b
    return tuple(z)


def power(x, n):
    # The binary recurrence with multipliers 1 or x.
    z = one
    for bit in bin(n)[2:]:
        z = mul(z, z)
        if bit == '1':
            z = mul(z, x)
    return z


def code_tests():
    assert mul(lam, inv) == one
    count = 0
    for k in (3, 7, 29, 103, 411):
        for q in (1, 5):
            l = tuple(q*a for a in power(lam, k))
            mu = tuple(F(a, q) for a in power(inv, k))
            assert mul(l, mu) == one
            for s, e in product(((0, F(3, 8), F(-5, 7)),
                                 (0, F(-1, 17), F(21, 55))),
                                ((20, 1, -2), (50, -4, 2))):
                y = mul(l, s)
                delta = (F(-1, 8), F(1, 16), F(1, 27))
                u = [a+d for a, d in zip(y, delta)]
                w = tuple(floor(z)+b for z, b in zip(u, e))
                beta = mul(mu, w)
                assert mul(l, beta) == w
                assert all((q*a).denominator == 1 for a in beta)
                # Exact expansion (8) and the constant term after truncation.
                diff = tuple(b-(z % 1)+d for b, z, d in zip(e, u, delta))
                assert mul(mu, diff) == tuple(a-b for a, b in zip(beta, s))
                scale = 2**40
                short = tuple(b-F(floor(z*scale) % scale, scale)+d
                              for b, z, d in zip(e, u, delta))
                assert abs(mul(mu, short)[0]-beta[0])*scale <= 6*max(mu)
                assert beta[0] > 0
                for p in (2, 3, 5, 7, 23, 2**33+9):
                    left = tuple(residue(a*q, p) for a in mu)
                    right = tuple(residue(z, p)+b for z, b in zip(u, e))
                    assert all((a-q*b) % p == 0
                               for a, b in zip(mul(left, right), beta))
                    count += 1
    return count


def windows():
    total = 0
    for m in range(20, 100):
        # Separation applies from m-1 to all windows with exponents m through m+4.
        assert (48 * 2**m)**2 <= (2**(m-1))**3
        assert 3 * 2**m < 2**(m+4)
        # Even a candidate with the scaled-sign check near its endpoints stays inside.
        for num in range(11, 38):
            assert F(1, 2) < F(num, 16) < 3
            total += 1
    return total


if __name__ == "__main__":
    print(f"{floor_tests()} signed residue tests")
    print(f"{code_tests()} cubic reconstructions modulo varying moduli")
    print(f"{windows()} window checks")
