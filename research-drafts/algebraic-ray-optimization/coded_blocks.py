"""Exact recognition of cubic norm blocks from ternary relation data.

A full-row-rank matrix A over F_3 records the prime exponents of the
radicands.  Its radius-two syndrome map is injective exactly when every
vanishing quadratic is a sum of the block polars.  This front end checks
that hypothesis and recovers rational shifts; it does not implement the
analytic all-height bound or enumerate an optimization box.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from itertools import combinations, product
from math import prod
from typing import Sequence
import sympy as sp

from block_arithmetic import (
    Completion, homogeneous_part, kernel_generators, norm_form, top_form,
    variables_for,
)

CONFERENCE = (
    (0, 1, 1, 1, 1, 1),
    (1, 0, 1, -1, -1, 1),
    (1, 1, 0, 1, -1, -1),
    (1, -1, 1, 0, 1, -1),
    (1, -1, -1, 1, 0, 1),
    (1, 1, -1, -1, 1, 0),
)
GOLAY_MATRIX = tuple(
    tuple(int(i == j) for j in range(5))
    + tuple(c % 3 for c in CONFERENCE[i + 1])
    for i in range(5)
)
FIVE_BLOCK_MATRIX = tuple(
    tuple(int(i == j) for j in range(4)) + (1,)
    for i in range(4)
)


def rank_mod_three(matrix: Sequence[Sequence[int]]) -> int:
    rows = [[int(x) % 3 for x in row] for row in matrix]
    if not rows:
        return 0
    rank = 0
    for column in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows))
                      if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = rows[rank][column]  # 1 and 2 are their own inverses.
        rows[rank] = [(x * inverse) % 3 for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank:
                multiplier = rows[i][column]
                rows[i] = [(x - multiplier * y) % 3
                           for x, y in zip(rows[i], rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return rank


def sparse_words(length: int, radius: int = 2):
    for weight in range(min(length, radius) + 1):
        for positions in combinations(range(length), weight):
            for entries in product((1, 2), repeat=weight):
                word = [0] * length
                for position, entry in zip(positions, entries):
                    word[position] = entry
                yield tuple(word)


def syndrome(matrix, word):
    return tuple(sum(a * b for a, b in zip(row, word)) % 3
                 for row in matrix)


def first_quadratic_collision(matrix):
    """Return two different weight-at-most-two words with one syndrome."""
    length = len(matrix[0])
    seen = {}
    for word in sparse_words(length):
        value = syndrome(matrix, word)
        if value in seen:
            return seen[value], word
        seen[value] = word
    return None


@dataclass(frozen=True)
class CodedBlockFamily:
    base_primes: tuple[int, ...]
    matrix: tuple[tuple[int, ...], ...]
    radicands: tuple[int, ...]

    @property
    def blocks(self):
        return len(self.radicands)

    @property
    def field_degree(self):
        return 3 ** len(self.base_primes)

    @property
    def quadratic_image_dimension(self):
        return 1 + 2 * self.blocks ** 2

    @property
    def polar_quotient_dimension(self):
        return self.blocks - 1


def certify_family(base_primes, matrix) -> CodedBlockFamily:
    primes = tuple(int(p) for p in base_primes)
    rows = tuple(tuple(int(x) for x in row) for row in matrix)
    if (not primes or len(set(primes)) != len(primes)
            or any(p == 3 or not sp.isprime(p) for p in primes)):
        raise ValueError("Base primes must be distinct primes different from 3")
    if len(rows) != len(primes) or not rows or not rows[0]:
        raise ValueError("Provide one nonempty matrix row per base prime")
    length = len(rows[0])
    if any(len(row) != length for row in rows):
        raise ValueError("The relation matrix must be rectangular")
    if any(x not in (0, 1, 2) for row in rows for x in row):
        raise ValueError("Matrix entries must be 0, 1, or 2")
    if rank_mod_three(rows) != len(rows):
        raise ValueError("The relation matrix must have full row rank")
    collision = first_quadratic_collision(rows)
    if collision is not None:
        left, right = collision
        relation = tuple((a - b) % 3 for a, b in zip(left, right))
        raise ValueError(
            "Extra quadratic relations: a nonzero kernel word has "
            f"weight {sum(x != 0 for x in relation)}: {relation}"
        )
    radicands = tuple(prod(p ** rows[i][j] for i, p in enumerate(primes))
                      for j in range(length))
    return CodedBlockFamily(primes, rows, radicands)


def product_depth(family: CodedBlockFamily, *, max_states: int = 1_000_000):
    """Exact covering radius by syndrome BFS; costs the field degree."""
    size = family.field_degree
    if size > max_states:
        raise ValueError("Exact depth enumeration exceeds max_states")
    rank = len(family.matrix)
    steps = tuple(tuple(sign * family.matrix[i][j] % 3 for i in range(rank))
                  for j in range(family.blocks) for sign in (1, 2))
    zero = (0,) * rank
    distance = {zero: 0}
    queue = deque([zero])
    while queue:
        vertex = queue.popleft()
        for step in steps:
            target = tuple((x + y) % 3 for x, y in zip(vertex, step))
            if target not in distance:
                distance[target] = distance[vertex] + 1
                queue.append(target)
    if len(distance) != size:
        raise ArithmeticError("Full-row-rank matrix did not span its syndromes")
    return max(distance.values())


def complete_coded_polynomial(family, weights, polynomial, variables=None):
    """Return the exact block completion, or None when Q(d) is nonzero.

    The family certificate makes the failure statement exact. A nonzero
    residual linear form still requires an algebraic sign test at the ray.
    """
    weights = tuple(sp.Rational(w) for w in weights)
    if (len(weights) != family.blocks or any(w <= 0 for w in weights)):
        raise ValueError("Provide one positive rational weight per block")
    if variables is None:
        variables = variables_for(family.blocks)
    if len(variables) != 2 * family.blocks + 1:
        raise ValueError("Incorrect variable count")
    poly = sp.Poly(polynomial, *variables, domain=sp.QQ)
    if poly.total_degree() > 3:
        raise ValueError("Expected degree at most three")
    radicands = family.radicands
    if sp.expand(homogeneous_part(poly.as_expr(), variables, 3)
                 - top_form(radicands, weights, variables)) != 0:
        raise ValueError("The leading form is not the certified block family")
    quadratic = sp.Poly(homogeneous_part(poly.as_expr(), variables, 2),
                        *variables, domain=sp.QQ)
    x = variables[0]
    coefficients, shifts = [], []
    for i, (radicand, weight) in enumerate(zip(radicands, weights)):
        y, z = variables[1 + 2*i:3 + 2*i]
        a = -quadratic.coeff_monomial(y*z) / radicand
        b = quadratic.coeff_monomial(y*y)
        c = quadratic.coeff_monomial(z*z) / radicand
        coefficients.extend((a, b, c))
        shifts.append((-a / (3*weight), -b / (3*weight*radicand),
                       -c / (3*weight*radicand)))
    reconstruction = sum(c*g for c, g in zip(
        coefficients, kernel_generators(radicands, variables)))
    if sp.expand(quadratic.as_expr() - reconstruction) != 0:
        return None
    shifted = sp.expand(sum(
        weight * norm_form(radicand, x-shift[0],
                           variables[1 + 2*i]-shift[1],
                           variables[2 + 2*i]-shift[2])
        for i, (radicand, weight, shift) in
        enumerate(zip(radicands, weights, shifts))))
    remainder = sp.Poly(poly.as_expr()-shifted, *variables, domain=sp.QQ)
    if remainder.total_degree() > 1:
        raise ArithmeticError("Rational block completion failed")
    constant = remainder.coeff_monomial(1)
    return Completion(tuple(shifts), sp.expand(remainder.as_expr()-constant),
                      constant, shifted)


if __name__ == "__main__":
    for primes, matrix in [
        ((2, 5, 7, 11), FIVE_BLOCK_MATRIX),
        ((2, 5, 7, 11, 13), GOLAY_MATRIX),
    ]:
        family = certify_family(primes, matrix)
        print({
            "blocks": family.blocks,
            "variables": 2 * family.blocks + 1,
            "radicands": family.radicands,
            "field_degree": family.field_degree,
            "quadratic_image": family.quadratic_image_dimension,
            "product_depth": product_depth(family),
        })

