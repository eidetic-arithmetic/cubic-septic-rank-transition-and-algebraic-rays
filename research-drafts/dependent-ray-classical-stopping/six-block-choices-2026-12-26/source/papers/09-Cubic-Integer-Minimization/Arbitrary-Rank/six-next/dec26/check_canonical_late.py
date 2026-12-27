"""Exact checks of the identities in canonical-late.md.

Use explicit nonunit multipliers at selected prefixes, including in a
nonmaximal order. This checks basis transitions, modular recovery, transport
of the corrections and uniqueness at scale boundaries. It does not implement
Lenstra's algorithm or test the analytic height or complexity bounds.
"""
from fractions import Fraction as F
from itertools import product
from math import floor

from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form


def mul(a, b, g):
    x, y, z = a
    u, v, w = b
    return (x*u+g*(y*w+z*v), x*v+y*u+g*z*w, x*w+y*v+z*u)


def mat(a, g):
    x, y, z = a
    return Matrix([[x, g*z, g*y], [y, x, g*z], [z, y, x]])


def scale(a, c):
    return tuple(c*t for t in a)


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def integral(a):
    assert all(F(x).denominator == 1 for x in a)
    return tuple(map(int, a))


def centered(x, modulus):
    return (x + modulus//2) % modulus - modulus//2


def cube_interval():
    m = 2**900
    lo, hi = m, 2*m
    while hi > lo+1:
        mid = (lo+hi)//2
        if mid**3 <= 2*m**3:
            lo = mid
        else:
            hi = mid
    return F(lo, m), F(hi, m)


lo, hi = cube_interval()


def magnitude(u, g):
    x, y, z = u
    left, right = (lo, hi) if g == 2 else (2*lo, 2*hi)
    b = x + min(y*left, y*right) + min(z*left**2, z*right**2)
    c = x + max(y*left, y*right) + max(z*left**2, z*right**2)
    assert b*c > 0
    return min(abs(b), abs(c)), max(abs(b), abs(c))


def packet(m, g):
    k = 2**(8+g.bit_length())
    u = (1, 0, 0)
    for _ in range(50*m//97):
        u = mul(u, (-1, 1, 0), 2)
    if m:
        if g == 16:
            # Four times the element, in the basis 1, 2r, 4r^2 for r^3=2.
            u = (4*u[0], 2*u[1], u[2])
        u = mul(u, ((1, 1, 0), (2, 0, 0), (3, -1, 0), (2, 0, 1))[m % 4], g)
    a = mat(u, g)
    q = abs(int(a.det()))
    inverse = integral(q*a.inv()[:, 0])
    assert mul(u, inverse, g) == (q, 0, 0)
    low, high = (t*2**m for t in magnitude(u, g))
    assert 1 <= q <= k**3 and low*k**2 >= 1 and high <= k
    assert q*k**4 >= high and q <= low*k**2  # b^2 = q/a
    return u, q, inverse, hermite_normal_form(a)


def test_prefixes(g, end):
    k = 2**(8+g.bit_length())
    p, prev = 0, packet(0, g)
    c = eye(3)[:, 0]
    steps = 0
    for digit in bin(end)[2:]:
        m = 2*p+int(digit)
        nxt = packet(m, g)
        u, q, adj, old = prev
        z = mul(nxt[0], mul(adj, adj, g), g)  # q^2 h
        assert mul(z, mul(u, u, g), g) == scale(nxt[0], q**2)
        assert max(map(abs, z)) <= k**20
        cols = []
        for i, j in product(range(3), repeat=2):
            col = mul(z, mul(old[:, i], old[:, j], g), g)
            assert all(x % (q*q) == 0 for x in col)
            cols.append(Matrix([x // (q*q) for x in col]))
        products = Matrix.hstack(*cols)
        new = hermite_normal_form(products)
        assert new == nxt[3] and int(new.det()) == nxt[1]
        transition = new.inv()*products
        assert all(t.is_Integer for t in transition)
        c = transition*Matrix([x*y for x in c for y in c])
        assert integral(new*c) == nxt[0]
        for modulus in (q, 2, 7, k**8):
            assert all((a-b) % modulus == 0 for a, b in
                       zip(new*c.applyfunc(lambda x: x % modulus), nxt[0]))
        p, prev = m, nxt
        steps += 1
    return steps


def test_transport(g, m):
    k = 2**(8+g.bit_length())
    u, q, adj, _ = packet(m, g)
    s = (0, F(-85, 29), F(26, 91))
    delta = (F(1, 23), F(-1, 8), F(1, 51))
    target = sub(mul(u, s, g), delta)  # Delta_m = -delta
    w = tuple(q*(floor(x/q)+a) for x, a in zip(target, (2, -1, 3)))
    beta = integral(scale(mul(adj, w, g), F(1, q)))
    assert mul(u, beta, g) == w
    e = tuple(x-floor(y) for x, y in zip(w, target))
    count = 0
    for d in (-2, -1, 1, 2):
        v, _, _, _ = packet(m+d, g)
        num = mul(tuple(t % (k**8) for t in v), adj, g)
        num = tuple(centered(t, k**8) for t in num)
        assert max(map(abs, num)) <= 4*k**6
        nu = scale(num, F(1, q))
        assert mul(nu, u, g) == v
        other = sub(mul(v, s, g), scale(delta, -1))  # Delta_m' = delta
        expected = tuple(a-floor(b) for a, b in zip(mul(v, beta, g), other))
        for precision in (0, k**10):
            def frac(t):
                return t % 1 if not precision else F(floor((t % 1)*precision), precision)
            residual = tuple(a-frac(b)-c for a, b, c in zip(e, target, delta))
            transported = tuple(a+frac(b)-c for a, b, c in
                                zip(mul(nu, residual, g), other, delta))
            assert all(abs(x-y) < F(1, 4) for x, y in zip(expected, transported))
            if not precision:
                assert transported == expected
            count += 1
    return count


def test_scale():
    total = 0
    for m in (32, 127, 510):
        assert 9*2**(2*(4*m//3)) <= 2**(3*(m-1))
        for a in range(64, 128):
            x = F(a*2**m, 64)
            for errors in product((-1, 0, 1), repeat=3):
                valid = set()
                for j, err in zip((m-1, m, m+1), errors):
                    t = x / 2**j
                    if j >= 32 and F(3, 4) <= t+F(err, 16) <= F(9, 4):
                        assert F(1, 2) < t < 3
                        valid.add(j)
                assert m in valid
                kept = {j for j in valid if not {j-2, j-1} & valid}
                assert kept == {min(valid)}
                total += 1
    return total


if __name__ == "__main__":
    samples = tuple(product((2, 16), (7, 29, 85, 253, 487)))
    print(sum(test_prefixes(*s) for s in samples), "ideal transitions")
    print(sum(test_transport(*s) for s in samples), "neighbor transports")
    print(test_scale(), "canonical scale checks")
