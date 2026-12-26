"""Exact tests for fourth.md and families.md. Run with python3 -B."""
from itertools import combinations, product
from pathlib import Path
import sys
import sympy as S

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_collisions import add, cap_lines, collisions, independent, times


def lists():
    for sign in (1, 2):
        columns = independent(4) + [(1, 1, 1, 0), (1, sign, 0, 1)]
        incidence = []
        colors = collisions(columns)
        for edges in colors.values():
            for other in edges[1:]:
                for orient in (1, -1):
                    row = [0] * 12
                    for coefficient, edge in [(1, edges[0]), (-1, other)]:
                        for j in edge:
                            row[2 * (abs(j) - 1) + int(orient * j < 0)] = coefficient
                    incidence.append(row)
        assert S.Matrix(incidence).rank() == 7

    assert list(colors.values()) == [
        [(1, 2), (-3, 5)], [(1, -2), (-4, 6)],
        [(1, 3), (-2, 5)], [(1, 4), (2, 6)],
        [(-1, 5), (2, 3)], [(1, -6), (2, -4)]]
    z = list(colors)
    assert {tuple(sorted(z.index(i)+1 for i in t)) for t in cap_lines(z)} == {
        (1, 4, 6), (2, 3, 5)}
    k = add(z[3], times(z[5], -1))
    assert k == (1, 2, 0, 2)
    assert {(a*(i+1), b*(j+1)) for i, j in combinations(range(6), 2)
            for a, b in product((1, -1), repeat=2)
            if add(times(z[i], a), times(z[j], b)) == k} == {
                (4, -6), (-1, -4), (1, 6)}


def coefficients():
    X, Y, U, V, H, K = variables = S.symbols("X Y U V H K")
    a, b, c, d, i, j, r, s = S.symbols("a b c d i j r s")
    weights = ((1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1))
    terms = [(a, i, X+U+K, Y+V+H), (b, j, -X-U+K, -Y-V+H),
             (c, r, X-V, Y-U), (d, s, -X+V, -Y+U)]
    W = S.Poly(sum(f*(P**2+P*R+R**2)+g*(P+R)
                   for f, g, P, R in terms), *variables)
    parts = {}
    for exponents, coefficient in W.terms():
        key = tuple(sum(t*w[k] for t, w in zip(exponents, weights)) % 3
                    for k in range(2))
        term = coefficient*S.prod(x**t for x, t in zip(variables, exponents))
        parts[key] = parts.get(key, 0) + term
    A, alpha, gamma = a+b+c+d, a-b, a+b-2*c-2*d
    L, M = i+r-j-s, i+s-j-r
    expected = {(2, 0): A*X**2+alpha*H*U+L*Y,
                (1, 0): A*Y**2+alpha*K*V+L*X,
                (0, 2): A*U**2+alpha*H*X+M*V,
                (0, 1): A*V**2+alpha*K*Y+M*U,
                (1, 2): 2*alpha*(K*U+H*Y)+gamma*X*V,
                (2, 1): 2*alpha*(H*V+K*X)+gamma*Y*U}
    for key, value in expected.items():
        assert S.expand(parts[key]-value) == 0
    lhs = -gamma*((X**2*V-Y*U**2)*X*U-(Y**2*U-X*V**2)*Y*V)
    rhs = gamma*(X*Y*(U**3-V**3)-U*V*(X**3-Y**3))
    assert S.expand(lhs-rhs) == 0


def plane():
    for vector in product((0, -1, 1), repeat=3):
        total = sum(x*y for x, y in zip(vector, (1, 4, -2)))
        assert (total % 9 == 0) == (vector == (0, 0, 0))
    a, b = S.symbols("a b")
    c = (a, b, 1-a-b)
    w = [(c[i-1]+c[i])/2 for i in range(3)]
    p = [0, c[0]-w[0], c[0]+c[1]-w[0]-w[1]]
    m = [p[i]+c[i]/2-w[i] for i in range(3)]
    for i in range(3):
        assert S.cancel(m[i]-m[0]) == 0
        assert S.cancel(p[i]-c[i-1]*w[i]/(c[i-1]+c[i])-m[0]) == 0


if __name__ == "__main__":
    lists()
    coefficients()
    plane()
    print("Both incidence ranks, collisions, fourth-point sums and six equations passed.")
