"""Exact arithmetic front end for Effective Optimization at Algebraic Rays.

This module recognizes/completes the independent prime-cubic block family.
It does not implement the all-height Matveev bound or a general optimizer.
The denominator routine is a necessary pointwise test, not a stopping oracle.
Requires Python 3 and SymPy. All polynomial computations are over QQ.
"""
from __future__ import annotations
from dataclasses import dataclass
from functools import reduce
from math import gcd
from typing import Sequence
import json
import sympy as sp


def variables_for(blocks: int):
    if blocks < 1:
        raise ValueError("At least one block is required")
    return (sp.Symbol("x"),) + tuple(
        symbol for i in range(1, blocks + 1)
        for symbol in sp.symbols(f"y{i} z{i}")
    )


def norm_form(p, x, y, z):
    return x**3 + p*y**3 + p**2*z**3 - 3*p*x*y*z


def validate_family(primes, weights):
    primes = tuple(int(p) for p in primes)
    weights = tuple(sp.Rational(w) for w in weights)
    if not primes or len(primes) != len(weights):
        raise ValueError("Provide one positive rational weight per prime")
    if len(set(primes)) != len(primes):
        raise ValueError("Distinct primes are required for product independence")
    if any(p == 3 or not sp.isprime(p) for p in primes):
        raise ValueError("Each parameter must be a prime different from 3")
    if any(w <= 0 for w in weights):
        raise ValueError("Weights must be positive")
    return primes, weights


def kernel_generators(primes, variables):
    x = variables[0]
    return tuple(
        form
        for i, p in enumerate(primes)
        for y, z in [variables[1+2*i:3+2*i]]
        for form in (x*x-p*y*z, y*y-x*z, p*z*z-x*y)
    )


def top_form(primes, weights, variables):
    x = variables[0]
    return sp.expand(sum(
        weight*norm_form(p, x, *variables[1+2*i:3+2*i])
        for i, (p, weight) in enumerate(zip(primes, weights))
    ))


def homogeneous_part(expression, variables, degree):
    polynomial = sp.Poly(expression, *variables, domain=sp.QQ)
    return sp.Add(*(
        coefficient*sp.prod(v**e for v, e in zip(variables, exponents))
        for exponents, coefficient in polynomial.terms()
        if sum(exponents) == degree
    ))


def recover_block_shifts(primes, weights, quadratic, variables):
    """Return the unique rational block shifts, or None if Q(d) != 0.

    The equivalence with Q(d)=0 uses the independent-prime theorem.
    This computation itself uses only rational coefficients.
    """
    primes, weights = validate_family(primes, weights)
    if len(variables) != 2*len(primes)+1:
        raise ValueError("Incorrect variable count")
    quadratic = sp.Poly(quadratic, *variables, domain=sp.QQ)
    if any(sum(exponents) != 2 for exponents, coefficient in quadratic.terms()
           if coefficient):
        raise ValueError("The input must be a homogeneous quadratic")
    x = variables[0]
    coefficients = []
    shifts = []
    for i, (p, weight) in enumerate(zip(primes, weights)):
        y, z = variables[1+2*i:3+2*i]
        a = -quadratic.coeff_monomial(y*z)/p
        b = quadratic.coeff_monomial(y*y)
        c = quadratic.coeff_monomial(z*z)/p
        coefficients.extend((a, b, c))
        shifts.append((-a/(3*weight), -b/(3*weight*p), -c/(3*weight*p)))
    reconstructed = sum(c*g for c, g in zip(
        coefficients, kernel_generators(primes, variables)
    ))
    if sp.expand(quadratic.as_expr()-reconstructed) != 0:
        return None
    return tuple(shifts)


@dataclass(frozen=True)
class Completion:
    shifts: tuple
    residual_linear: sp.Expr
    constant: sp.Rational
    shifted_norm_sum: sp.Expr

    @property
    def critical(self):
        return self.residual_linear == 0


def complete_polynomial(primes, weights, polynomial, variables=None):
    """Recognize f=C+Q+L+c and complete Q when Q(d)=0.

    None means Q(d) != 0, whose sign remains a separate exact algebraic test.
    A nonzero residual linear form likewise needs its sign at d.
    """
    primes, weights = validate_family(primes, weights)
    if variables is None:
        variables = variables_for(len(primes))
    poly = sp.Poly(polynomial, *variables, domain=sp.QQ)
    if poly.total_degree() > 3:
        raise ValueError("Expected degree at most three")
    if sp.expand(homogeneous_part(poly.as_expr(), variables, 3)
                 - top_form(primes, weights, variables)) != 0:
        raise ValueError("The leading form is not the supplied block family")
    quadratic = homogeneous_part(poly.as_expr(), variables, 2)
    shifts = recover_block_shifts(primes, weights, quadratic, variables)
    if shifts is None:
        return None
    x = variables[0]
    shifted = sp.expand(sum(
        weight*norm_form(p, x-shift[0],
                        variables[1+2*i]-shift[1],
                        variables[2+2*i]-shift[2])
        for i, (p, weight, shift) in enumerate(zip(primes, weights, shifts))
    ))
    remainder = sp.Poly(poly.as_expr()-shifted, *variables, domain=sp.QQ)
    if remainder.total_degree() > 1:
        raise ArithmeticError("Completion identity failed")
    constant = remainder.coeff_monomial(1)
    linear = sp.expand(remainder.as_expr()-constant)
    return Completion(shifts, linear, constant, shifted)


def recovered_denominator(q: int, degree: int, values: Sequence[int]) -> int:
    """LCD of the normalized readings P_j(w)/q**(degree-1), using one gcd."""
    if not isinstance(q, int) or q < 1:
        raise ValueError("The clock must be a positive integer")
    if not isinstance(degree, int) or degree < 1:
        raise ValueError("The product degree must be a positive integer")
    if any(not isinstance(value, int) for value in values):
        raise ValueError("Polynomial readings must be integers")
    denominator = q**(degree-1)
    common = reduce(gcd, values, denominator)
    return denominator//common


if __name__ == "__main__":
    primes, weights = (2, 5), (sp.Rational(1), sp.Rational(1))
    variables = variables_for(2)
    x, y, z, u, v = variables
    polynomial = norm_form(2, x, y, z)+norm_form(5, x-1, u, v)
    completed = complete_polynomial(primes, weights, polynomial, variables)
    assert completed is not None
    print(json.dumps({
        "example": "N_2(x,y,z) + N_5(x-1,u,v)",
        "shifts": [[str(entry) for entry in shift]
                   for shift in completed.shifts],
        "residual_linear": str(completed.residual_linear),
        "constant": str(completed.constant),
        "critical": completed.critical,
        "scope": "Exact normal-form recognition; no exhaustive optimizer is run."
    }, indent=2))

