"""Finite checks for the two-slot identities and auxiliary-polynomial budget.

We do not construct the enormous prime in the vanishing theorem. We
check the identities in truncated Witt rings using the model Z/p^2.
"""

from itertools import product
from math import isqrt
from random import Random


def slots(a, p):
    return (a % p, ((a-a**p)//p) % p)


def evaluate(f, x):
    v = 0
    for c in reversed(f):
        v = v*x+c
    return v


def witt_ratios():
    rng = Random(419)
    total = 0
    for p in [3, 5, 7, 11, 13]:
        for _ in range(300):
            d = rng.randint(2, 19)
            x, y, z = (rng.randrange(p*p) for _ in range(3))
            if y % p == 0:
                continue
            f = [rng.randint(-12, 12) for _ in range(d+1)]
            X, U = slots(x, p)
            Y, V = slots(y, p)
            Z, W = slots(z, p)
            t = x*pow(y, -1, p*p) % (p*p)
            v = z*pow(y, -d, p*p) % (p*p)
            T, J = slots(t, p)
            A, B = slots(v, p)
            assert (T*Y-X) % p == 0
            assert (Y**(2*p)*J-Y**p*U+X**p*V) % p == 0
            assert (A*Y**d-Z) % p == 0
            assert (Y**((d+1)*p)*B-Y**p*W+d*Z**p*V) % p == 0
            f0, f1 = slots(evaluate(f, t) % (p*p), p)
            r = sum(c*x**i*y**(d-i) for i, c in enumerate(f))-z
            r0, r1 = slots(r % (p*p), p)
            carry = (f0**p-A**p-(f0-A)**p)//p
            assert ((f0**p-A**p)*Y**(d*p)-r0**p) % p == 0
            assert ((f1-B+carry)*Y**((d+1)*p)-r1*Y**p+d*V*r0**p) % p == 0
            total += 1
    print(total, "Witt ratios and two equations, including nonzero remainders")


def multiply(f, g):
    out = [0]*(len(f)+len(g)-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i+j] += x*y
    return out


def derivatives():
    count = 0
    for p in [3, 5, 7, 11]:
        # The second coordinate at u=0 is (f(t^p)-f(t)^p)/p.
        for coeff in product(range(-1, 2), repeat=4):
            f = [*coeff, 1]
            g = [1]
            for _ in range(p-1):
                g = multiply(f, g)
            eta = [-x for x in multiply(g, f)]
            for i, x in enumerate(f):
                eta[i*p] += x
            assert all(x % p == 0 for x in eta)
            df = [i*x for i, x in enumerate(f) if i]
            lhs = [i*(x//p) for i, x in enumerate(eta) if i]
            for i, x in enumerate(df):
                lhs[(i+1)*p-1] -= x**p
            assert all((x+y) % p == 0 for x, y in zip(lhs, multiply(g, df)))
            count += 1
    print(count, "formal divided derivatives")


def budgets():
    for d in range(9, 2001):
        b = isqrt(8*d+1)
        K, k = 100*d*d, (100*d)**4
        L = (d-1)*(1+2*d)*b
        assert d > b and K >= (b+2)*d
        assert k > 4*(b+1)*L and k > 2*d*b
        assert sum(b-2*i for i in range(b//2+1)) > 2*d
        assert k > 16*d
    print("Auxiliary degree and jet budgets from 9 to 2000")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    witt_ratios()
    derivatives()
    budgets()
