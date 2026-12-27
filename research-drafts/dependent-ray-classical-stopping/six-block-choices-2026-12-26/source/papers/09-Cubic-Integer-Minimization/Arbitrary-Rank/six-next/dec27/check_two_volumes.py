"""Exact finite checks for two-volumes.md. Uses SymPy."""

from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import gcd
from random import Random

from sympy import Matrix, eye, zeros


def exterior(x, r):
    return Matrix([[x.extract(i, j).det() for j in combinations(range(x.cols), r)]
                   for i in combinations(range(x.rows), r)])


def change(n, rng):
    a = eye(n)
    for _ in range(n*2):
        i, j = rng.sample(range(n), 2)
        a[i, :] += rng.choice((-2, -1, 1, 2))*a[j, :]
    assert abs(a.det()) == 1
    return a


def exact_volumes():
    rng = Random(464218)
    total = 0
    for p, q in ((2, 4), (3, 3), (4, 3), (4, 5), (5, 5)):
        for r in range(1, min(p, q)+1):
            for h in (1, 2):
                c = change(p, rng)[:, :r]
                w = change(q, rng)
                rows = w[:, :r]
                normal = w.inv().T[:, r:]
                assert rows.T*normal == zeros(r, q-r)
                small = change(q, rng)[:, :h]
                projection = small*(small.T*small).inv()*small.T
                d = eye(q) - projection*3/4
                assert d.det() == Fraction(1, 4)**h
                pivot = 2*eye(r)
                pivot[0, 0] = -3
                x = c*pivot*rows.T
                g = abs(reduce(gcd, map(int, exterior(x, r))))
                assert g == abs(pivot.det())
                gram = normal.T*d.inv().T*d.inv()*normal
                lhs = sum(a*a for a in exterior(x*d, r))
                rhs = g*g*(c.T*c).det()*d.det()**2*gram.det()
                assert lhs == rhs
                total += 1
    print(total, "exact factorizations of squared exterior norms")


def costs():
    total = 0
    for p in range(1, 200):
        for h in range(1, min(3, p)+1):
            q = 1+max(h*p*(p-1), 3*h*p)
            for r in range(h, p):
                a, b = Fraction(p-r, p), Fraction(h*(q-r), q)
                assert a+b > h
            loss = Fraction(3*h*p, 2*q)
            assert loss < Fraction(1, 2)
            total += 1
    print(total, "width and precision tests")


if __name__ == "__main__":
    exact_volumes()
    costs()
