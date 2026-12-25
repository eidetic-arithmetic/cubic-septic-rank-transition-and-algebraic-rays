"""Independent exact checks for the affine-ray companion.

All checks are finite or symbolic. They do not prove the analytic bounds.
Run with assertions enabled: python3 check_affine_rays.py
"""
from itertools import combinations_with_replacement, product
from functools import reduce
from fractions import Fraction
from math import gcd, lcm
import random
import sympy as sp
from block_arithmetic import (
    variables_for, norm_form, kernel_generators, top_form,
    complete_polynomial, recover_block_shifts, recovered_denominator
)


def independent_evaluation(primes):
    """Quadratic monomials evaluated in the formal independent radical basis.

    theta_i**3=1/p_i.  This routine does not use kernel_generators.
    """
    r = len(primes)
    coordinates = [(0,)*r]
    for i in range(r):
        for exponent in (1, 2):
            row = [0]*r
            row[i] = exponent
            coordinates.append(tuple(row))
    entries, basis = [], set()
    pairs = list(combinations_with_replacement(range(2*r+1), 2))
    for i, j in pairs:
        power = tuple(a+b for a, b in zip(coordinates[i], coordinates[j]))
        reduced = tuple(e % 3 for e in power)
        coefficient = sp.prod(sp.Rational(1, p)**(e//3)
                              for p, e in zip(primes, power))
        basis.add(reduced)
        entries.append((reduced, coefficient))
    basis = sorted(basis)
    index = {exponent: i for i, exponent in enumerate(basis)}
    matrix = sp.zeros(len(basis), len(pairs))
    for column, (exponent, coefficient) in enumerate(entries):
        matrix[index[exponent], column] = coefficient
    return matrix, pairs


def coefficient_column(expression, variables, pairs):
    polynomial = sp.Poly(expression, *variables, domain=sp.QQ)
    return sp.Matrix([polynomial.coeff_monomial(variables[i]*variables[j])
                      for i, j in pairs])


def check_kernel_ranks():
    rows = []
    for r in range(1, 6):
        primes = (2, 5, 7, 11, 13)[:r]
        variables = variables_for(r)
        evaluation, pairs = independent_evaluation(primes)
        generators = kernel_generators(primes, variables)
        generator_matrix = sp.Matrix.hstack(*(
            coefficient_column(g, variables, pairs) for g in generators))
        c = top_form(primes, [1]*r, variables)
        polar_matrix = sp.Matrix.hstack(*(
            coefficient_column(sp.diff(c, variable), variables, pairs)
            for variable in variables
        ))
        assert evaluation.rank() == 2*r*r+1
        assert len(pairs)-evaluation.rank() == 3*r
        assert generator_matrix.rank() == 3*r
        assert evaluation*generator_matrix == sp.zeros(evaluation.rows, 3*r)
        assert polar_matrix.rank() == 2*r+1
        rows.append((r, 3**r, len(pairs), evaluation.rank(), 3*r, r-1))
    print("Exact rank rows (blocks, field degree, quadrics, image, kernel, polar defect):")
    for row in rows:
        print(" ", row)


def check_completions():
    rng = random.Random(117083)
    count = 0
    for r in range(2, 5):
        primes = (2, 5, 7, 11)[:r]
        variables = variables_for(r)
        x = variables[0]
        for trial in range(12):
            weights = tuple(sp.Rational(rng.randint(1, 7), rng.randint(1, 5))
                            for _ in range(r))
            shifts = tuple(tuple(sp.Rational(rng.randint(-5, 5),
                                             rng.randint(1, 5))
                                 for _ in range(3)) for _ in range(r))
            residual = 0 if trial % 3 == 0 else sum(
                rng.randint(-3, 3)*variable for variable in variables)
            constant = sp.Rational(rng.randint(-11, 11), rng.randint(1, 7))
            shifted = sp.expand(sum(
                weight*norm_form(p, x-b[0],
                                 variables[1+2*i]-b[1],
                                 variables[2+2*i]-b[2])
                for i, (p, weight, b) in enumerate(zip(primes, weights, shifts))
            ))
            polynomial = sp.expand(shifted+residual+constant)
            result = complete_polynomial(primes, weights, polynomial, variables)
            assert result is not None
            assert result.shifts == shifts
            assert sp.expand(result.residual_linear-residual) == 0
            assert result.constant == constant
            assert sp.expand(result.shifted_norm_sum-shifted) == 0
            assert result.critical == (residual == 0)
            count += 1
        # A cross-block product has nonzero value at d.
        assert recover_block_shifts(primes, [1]*r,
                                    variables[1]*variables[3], variables) is None
        # With zero Q, the residual survives exactly.
        result = complete_polynomial(primes, [1]*r,
                                     top_form(primes, [1]*r, variables)+x,
                                     variables)
        assert result is not None and result.residual_linear == x
    print(f"Exact rational completions: {count}; nonkernel and residual controls: 6")


def check_no_rational_center():
    x, y, z, u, v = variables_for(2)
    variables = (x, y, z, u, v)
    c = norm_form(2, x, y, z)+norm_form(5, x, u, v)
    f = norm_form(2, x, y, z)+norm_form(5, x-1, u, v)
    q = -3*x*x+15*u*v
    assert sp.expand(f-c-q-3*x+1) == 0
    _, pairs = independent_evaluation((2, 5))
    matrix = sp.Matrix.hstack(*(
        coefficient_column(-sp.diff(c, variable), variables, pairs)
        for variable in variables))
    target = coefficient_column(q, variables, pairs)
    assert matrix.rank() == 5
    assert matrix.row_join(target).rank() == 6
    completed = complete_polynomial((2, 5), (1, 1), f, variables)
    assert completed.shifts == ((0, 0, 0), (1, 0, 0))
    assert completed.residual_linear == 0
    # Dependent third radical theta_10 = theta_2 theta_5:
    # y_2*y_5 - x*y_10 is a cross-block relation absent from prime families.
    A, B = sp.symbols("A B")
    direction = (1, A, A*A, B, B*B, A*B, A*A*B*B)
    dependent_evaluation = sp.zeros(9, 28)
    for column, (i, j) in enumerate(combinations_with_replacement(range(7), 2)):
        for (a, b), coefficient in sp.Poly(direction[i]*direction[j], A, B).terms():
            row = 3*(a % 3)+(b % 3)
            dependent_evaluation[row, column] += coefficient*sp.Rational(1, 2)**(a//3)*sp.Rational(1, 5)**(b//3)
    assert dependent_evaluation.rank() == 9
    assert 28-dependent_evaluation.rank() == 19
    # Its monomial is outside the local polar support in a three-block top.
    variables3 = variables_for(3)
    dependent_cross = variables3[1]*variables3[3]-variables3[0]*variables3[5]
    generators = kernel_generators((2, 5, 10), variables3)
    pairs3 = list(combinations_with_replacement(range(7), 2))
    gmat = sp.Matrix.hstack(*(
        coefficient_column(g, variables3, pairs3) for g in generators))
    col = coefficient_column(dependent_cross, variables3, pairs3)
    assert dependent_evaluation*col == sp.zeros(9, 1)
    assert gmat.row_join(col).rank() == gmat.rank()+1
    print("No-global-rational-center rank obstruction: 5 -> 6")
    print("Dependent third radical: cross-block relation outside local polar span")


def check_norm_orbit():
    # Multiplication by epsilon=1+alpha+alpha^2, alpha^3=2.
    multiplication = sp.Matrix([[1, 2, 2], [1, 1, 2], [1, 1, 1]])
    assert multiplication.det() == 1
    # Explicit second fixed-field unit used in the polynomial-witness proof.
    assert 41**3+5*24**3+25*14**3-15*41*24*14 == 1
    vector = sp.Matrix([1, 0, 0])
    records = []
    for n in range(1, 33):
        vector = multiplication*vector
        a, b, c = map(int, vector)
        q, z1, z2 = 3*a, 6*c, 6*b
        value = 4*q**3+2*z1**3+z2**3-6*q*z1*z2
        assert value == 108
        assert q > 0 and z1 > 0 and z2 > 0
        # Check norm epsilon^n=1 independently in its power basis.
        assert a**3+2*b**3+4*c**3-6*a*b*c == 1
        records.append((q, z1, z2))
    t, theta, e = sp.symbols("t theta e")
    for k in range(1, 7):
        assert sp.expand(t**(k-1)*(theta*t+e)-theta*t**k-t**(k-1)*e) == 0
    print("Integral unit orbit: 32 exact levels = 108; product identities: 6")
    return records


def check_denominators(records):
    checks = 0
    for q in range(1, 41):
        for k in range(1, 5):
            for seed in range(7):
                values = (q**k+seed, 2*q**k-3*seed, seed*(seed-1))
                actual = reduce(lcm,
                                (Fraction(v, q**(k-1)).denominator for v in values),
                                1)
                assert recovered_denominator(q, k, values) == actual
                checks += 1
    for q, z1, z2 in records:
        # Degree-2 recovery in K=Q(alpha): basis 1, alpha, alpha^2.
        # P0=x0^2, P1=x0*x1, P2=x1^2.
        values = (q*q, q*z1, z1*z1)
        assert recovered_denominator(q, 2, values) == (
            q//gcd(q, z1*z1))
    print(f"Exact gcd versus rational LCD: {checks}; orbit denominator checks: {len(records)}")


def check_recurrence_identities():
    t, theta, offset = sp.symbols("t theta offset")
    samples = [t*theta**i+offset for i in range(7)]
    for i in range(6):
        assert sp.expand(samples[i+1]-samples[i]
                         -t*(theta-1)*theta**i) == 0
    b0, b1, b2 = sp.symbols("b0 b1 b2")
    minor = (t+b0)*(t*theta**2+b2)-(t*theta+b1)**2
    expected = t*(b2+theta**2*b0-2*theta*b1)+b0*b2-b1*b1
    assert sp.expand(minor-expected) == 0
    exponent_cases = 0
    for m in range(5, 101):
        for degree in range(4, (3*m-1)//2+1):
            if not 2*degree < 3*m:
                continue
            kappa = Fraction(degree-1, 2*degree+1)
            assert Fraction(degree-m+2, degree+m-2) <= kappa
            assert Fraction(degree, m)-1 <= kappa
            exponent_cases += 1
    print(f"Offset filter: 6 identities; raw Hankel identity: 1; gap exponent cases: {exponent_cases}")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_kernel_ranks()
    check_completions()
    check_no_rational_center()
    records = check_norm_orbit()
    check_denominators(records)
    check_recurrence_identities()
    print("PASS: exact symbolic and finite checks; analytic theorems remain paper proofs.")


if __name__ == "__main__":
    main()

