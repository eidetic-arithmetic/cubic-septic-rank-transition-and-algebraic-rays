"""Exact checks for the long-record recurrence section.

These finite identities are independent checks, not proofs of all-height bounds.
"""
from fractions import Fraction
from math import factorial
import sympy as sp

x, n = sp.symbols("x n")


def rem(poly, F):
    return sp.expand(sp.rem(sp.expand(poly), F, x))


def jet_checks():
    count = 0
    fields = [x**d - 2 for d in range(2, 8)]
    fields += [x**3 - 3*x + 1, 2*x**3 + 3*x + 1]
    for F in fields:
        assert sp.Poly(F, x).is_irreducible
        for r in range(1, 5):
            p = (r + 1)*n**r + 3*n**(r - 1) - 5
            leading = sp.Poly(p, n).LC()
            P = sp.Poly(F**r, x)
            computed = sum(P.nth(j)*x**j*p.subs(n, n+j)
                           for j in range(P.degree()+1))
            expected = factorial(r)*leading*(x*sp.diff(F,x))**r
            assert rem(computed - expected, F) == 0
            assert rem(P.as_expr(), F) == 0
            count += 1
    return count


def quotient_annihilator(F, values, s, upper):
    degree = sp.degree(F, x)
    for k in range(upper+1):
        columns = []
        for j in range(k+1):
            column = []
            for i in range(s):
                value = sp.Poly(rem(values(i+j), F), x)
                column.extend(value.nth(a) for a in range(1, degree))
            columns.append(sp.Matrix(column))
        matrix = sp.Matrix.hstack(*columns)
        for vector in matrix.nullspace():
            if vector[k]:
                vector /= vector[k]
                return sp.expand(sum(vector[j]*x**j for j in range(k+1)))
    raise AssertionError("no annihilator in supplied recurrence range")


def module_checks():
    F = x**3 - 2
    cases = [
        (lambda i: x**i, F, 3),
        (lambda i: i*x**i, F**2, 6),
        (lambda i: x, x-1, 1),
        (lambda i: x**i+x*2**i, F*(x-2), 4),
        (lambda i: sp.Integer(i), sp.Integer(1), 2),
    ]
    for values, expected, s in cases:
        found = quotient_annihilator(F, values, s, s)
        assert sp.expand(found-expected) == 0, (found, expected)
    F = x**3 - 3*x + 1
    phi = x**2-2
    assert rem(F.subs(x,phi),F) == 0
    found = quotient_annihilator(F,lambda i:phi**i,3,3)
    assert sp.expand(found-F) == 0
    assert sp.Matrix([[1,0,-2],[0,1,0],[0,0,1]]).rank() == 3
    return len(cases)+1


def explicit_cutoff_check():
    assert Fraction(309,280)**7 < 2
    assert Fraction(31,28)**7 > 2
    assert Fraction(3,1)/Fraction(9,20) == Fraction(20,3)
    return 3


if __name__ == "__main__":
    print(f"{jet_checks()} exact polynomial-jet filter identities")
    print(f"{module_checks()} minimal annihilators modulo rational sequences")
    print(f"{explicit_cutoff_check()} rational checks of the explicit cutoff")
