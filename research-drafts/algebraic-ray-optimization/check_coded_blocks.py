"""Exact checks for dependent norm blocks, finite codes, and the critical example.

These computations verify the displayed finite algebraic identities.  They
do not replace the analytic estimates or the general proofs in the paper.
"""
from collections import Counter
from itertools import product
import sympy as sp
from coded_blocks import (
    CONFERENCE, FIVE_BLOCK_MATRIX, GOLAY_MATRIX, certify_family,
    complete_coded_polynomial, product_depth, syndrome,
)
from block_arithmetic import (
    homogeneous_part, kernel_generators, norm_form, top_form, variables_for,
)


def conference_and_code():
    matrix = sp.Matrix(CONFERENCE)
    assert matrix == matrix.T
    assert matrix * matrix == 5 * sp.eye(6)
    assert sp.Matrix.hstack(sp.eye(6), matrix) * sp.Matrix.vstack(
        sp.eye(6), matrix) == 6 * sp.eye(6)
    distribution = Counter()
    extended_min, punctured_min = 12, 11
    codewords = set()
    for a in product(range(3), repeat=6):
        b = tuple(sum(a[j] * CONFERENCE[j][i] for j in range(6)) % 3
                  for i in range(6))
        extended = a + b
        word = a[1:] + b
        assert all(v == 0 for v in syndrome(GOLAY_MATRIX, word))
        weight = sum(v != 0 for v in extended)
        assert weight % 3 == 0
        punctured_weight = sum(v != 0 for v in word)
        distribution[punctured_weight] += 1
        codewords.add(word)
        if any(a):
            extended_min = min(extended_min, weight)
            punctured_min = min(punctured_min, punctured_weight)
    assert len(codewords) == 3**6
    assert (extended_min, punctured_min) == (6, 5)
    assert distribution == {0: 1, 5: 132, 6: 132, 8: 330, 9: 110, 11: 24}
    print("Conference identity C^2=5I; 729 codewords; weight distribution:",
          dict(sorted(distribution.items())))


def image_dimension(matrix):
    """Independent calculation from all degree-two coordinate monomials."""
    s, r = len(matrix), len(matrix[0])
    readings = [(0,) * s]
    for j in range(r):
        readings.extend(tuple(e * matrix[i][j] % 3 for i in range(s))
                        for e in (1, 2))
    image = set()
    for i, left in enumerate(readings):
        for right in readings[i:]:
            image.add(tuple((a + b) % 3 for a, b in zip(left, right)))
    return len(readings), len(image)


def examples_and_failures():
    for primes, matrix, expected in [
        ((2, 5), ((1, 0), (0, 1)), (9, 9, 2)),
        ((2, 5, 7, 11), FIVE_BLOCK_MATRIX, (81, 51, 3)),
        ((2, 5, 7, 11, 13), GOLAY_MATRIX, (243, 243, 2)),
    ]:
        family = certify_family(primes, matrix)
        n, image = image_dimension(matrix)
        assert (family.field_degree, image, product_depth(family)) == expected
        quadrics = n * (n + 1) // 2
        assert quadrics - image == 3 * family.blocks
        print("Certified family (blocks, degree, quadratic image, depth):",
              (family.blocks, family.field_degree, image, product_depth(family)))
    bad = [
        ((2, 5), ((1, 0, 1), (0, 1, 1))),
        ((2, 5, 7), ((1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1))),
    ]
    for primes, matrix in bad:
        try:
            certify_family(primes, matrix)
        except ValueError as exc:
            assert "Extra quadratic relations" in str(exc)
        else:
            raise AssertionError("Low-weight dependence was not detected")
    n, image = image_dimension(bad[0][1])
    assert (n, image, n*(n+1)//2-image) == (7, 9, 19)
    print("Weight-three and weight-four dependencies rejected; triple has 19 quadrics")


def rational_completions():
    count = 0
    for primes, matrix in [
        ((2, 5, 7, 11), FIVE_BLOCK_MATRIX),
        ((2, 5, 7, 11, 13), GOLAY_MATRIX),
    ]:
        family = certify_family(primes, matrix)
        variables = variables_for(family.blocks)
        x = variables[0]
        weights = tuple(sp.Rational(i+1, i+2) for i in range(family.blocks))
        shifts = tuple(tuple(sp.Rational((i+2)*(j+1)-3, i+j+2)
                             for j in range(3)) for i in range(family.blocks))
        translated = sp.expand(sum(
            weight * norm_form(p, x-shift[0], variables[1+2*i]-shift[1],
                               variables[2+2*i]-shift[2])
            for i, (p, weight, shift) in
            enumerate(zip(family.radicands, weights, shifts))))
        for residual in (sp.Integer(0), x + 2*variables[-1]):
            f = translated + residual - sp.Rational(7, 13)
            out = complete_coded_polynomial(family, weights, f, variables)
            assert out is not None and out.shifts == shifts
            assert out.residual_linear == residual
            assert out.constant == -sp.Rational(7, 13)
            assert sp.expand(out.shifted_norm_sum + out.residual_linear
                             + out.constant - f) == 0
            count += 1
        # A cross-block monomial lies outside the polar kernel for a certificate.
        f = top_form(family.radicands, weights, variables) + variables[1]*variables[3]
        assert complete_coded_polynomial(family, weights, f, variables) is None
    print("Exact coded rational completions:", count, "; nonkernel controls: 2")


def critical_dependent_example():
    a, b = sp.symbols("a b")
    variables = variables_for(3)
    x, y1, z1, y2, z2, y3, z3 = variables
    C = top_form((2, 5, 10), (1, 1, 1), variables)
    Q = x*y3-y1*y2
    L = z3/3
    d = (1, a, a*a, b, b*b, a*b, a*a*b*b)
    center = (0, 2*a*a*b/9, b/18, 2*a*b*b/9, a/45,
              -2*a*a*b*b/9, -sp.Rational(1, 90))

    def reduce_field(expression):
        total = 0
        for (i, j), coefficient in sp.Poly(sp.expand(expression), a, b).terms():
            total += coefficient * sp.Rational(1, 2)**(i//3) \
                * sp.Rational(1, 5)**(j//3) * a**(i % 3) * b**(j % 3)
        return sp.expand(total)

    at_d = dict(zip(variables, d))
    at_center = dict(zip(variables, center))
    gradient = sp.Matrix([sp.diff(Q, v).subs(at_d) for v in variables])
    hessian = sp.hessian(C, variables).subs(at_d)
    assert reduce_field(Q.subs(at_d)) == 0
    assert all(reduce_field(e) == 0
               for e in hessian*sp.Matrix(center) + gradient)
    assert reduce_field(L.subs(at_d) + gradient.dot(sp.Matrix(center))/2) == 0
    assert reduce_field((C+Q+L).subs(at_center)) == -sp.Rational(1, 135)
    # The new quadratic is not a combination of the 9 native block polars.
    monomials = sp.Poly(Q, *variables).monoms()
    assert (0, 1, 0, 1, 0, 0, 0) in monomials
    assert all(sp.Poly(g, *variables).coeff_monomial(y1*y2) == 0
               for g in kernel_generators((2, 5, 10), variables))
    print("Dependent critical triple: exact stationarity, zero drift, f(a)=-1/135")


if __name__ == "__main__":
    conference_and_code()
    examples_and_failures()
    rational_completions()
    critical_dependent_example()
    print("PASS: finite algebra and exact identities; all-height proofs are in the manuscript.")

