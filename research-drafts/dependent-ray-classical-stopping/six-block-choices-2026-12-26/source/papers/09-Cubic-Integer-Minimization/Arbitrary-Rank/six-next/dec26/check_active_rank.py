"""Finite checks for active-rank.md. No interpolation matrices are built."""

from collections import defaultdict
from itertools import combinations, product
from math import comb

from sympy import expand, symbols


def signed(p, m):
    return tuple(m * x % 3 for x in p)


def add(p, q):
    return tuple((x + y) % 3 for x, y in zip(p, q))


def projective(p):
    return min(p, signed(p, -1))


def cycle(n, sign):
    """Shared columns e_i and private pairs with one possible twist."""
    basis = [tuple(int(i == j) for j in range(2 * n)) for i in range(2 * n)]
    columns = basis.copy()
    common = []
    for i in range(n):
        h = add(basis[i], signed(basis[(i + 1) % n], sign if i == n - 1 else -1))
        common.append(projective(h))
        columns.append(add(h, signed(basis[n + i], -1)))
    reps = defaultdict(list)
    for (i, p), (j, q) in combinations(enumerate(columns), 2):
        for m in (1, -1):
            reps[projective(add(p, signed(q, m)))].append((i, j, m))
    assert set(reps).isdisjoint({projective(p) for p in columns})
    sizes = sorted(len(v) for v in reps.values() if len(v) >= 2)
    if n == 2:
        assert sizes == ([2] * 6 + [3] if sign == -1 else [2] * 6)
        return
    assert sizes == [2] * (3 * n)
    collisions = {p for p, v in reps.items() if len(v) >= 2}
    lines = set()
    for p, q in combinations(collisions, 2):
        for m in (1, -1):
            h = projective(add(p, signed(q, m)))
            if h in collisions:
                lines.add(frozenset((p, q, h)))
    assert lines == ({frozenset(common)} if n == 3 and sign == -1 else set())


def triangle():
    """Expand the shared-slot quadratic in the ternary group algebra."""
    w, v, d = (symbols(f"{name}0:3") for name in ("w", "v", "d"))
    u, U = symbols("u0:3"), symbols("U0:3")
    e = [tuple(int(i == j) for j in range(3)) for i in range(3)]
    triples = [(i, (i + 1) % 3, (i + 2) % 3) for i in range(3)]
    h = [add(e[j], signed(e[k], -1)) for i, j, k in triples]

    # A tuple stores the block, its signed slot, the degree and the value.
    # Combine the two private weights and common-coordinate shifts for each pair.
    terms = []
    for i, j, k in triples:
        for m, a in ((1, u[i]), (-1, U[i])):
            t = signed(h[i], m)
            terms += [(j, m, t, a), (k, -m, t, a), (3 + i, m, t, -a)]
    data = defaultdict(int)
    weights = w + v
    # Translating only the private slots realizes arbitrary D_i.
    shifts = (0,) * 3 + tuple(-x for x in d)
    for i, slot, t, a in terms:
        data[t] += shifts[i] * a
    for (i, s, t, a), (j, r, z, b) in product(terms, repeat=2):
        if i == j and s >= r:
            data[add(t, z)] += weights[i] * a * b
    for i, j, k in triples:
        for m, x, X in ((1, u, U), (-1, U, u)):
            value = (w[j] + w[k] + v[i]) * x[i]**2 + d[i] * X[i] + w[i] * x[j] * x[k]
            assert expand(data[signed(h[i], -m)] - value) == 0
            fourth = signed(add(h[i], signed(h[j], -1)), m)
            value = 2 * sum(w[c] * x[a] * X[b] for a, b, c in triples)
            assert expand(data[fourth] - value) == 0

    def quadratic(x):
        return tuple(x[i]**2 - x[j] * x[k] for i, j, k in triples)

    scale = sum(x**3 for x in u) - 3 * u[0] * u[1] * u[2]
    for a, b in zip(quadratic(quadratic(u)), u):
        assert expand(a - scale * b) == 0
    t = symbols("t0:3")
    T = sum(t)
    discr = (2 - T)**2 - 4 * (1 - T + sum(t[i] * t[j] for i, j, k in triples))
    assert expand(discr - sum(x * (2 * x - T) for x in t)) == 0


def counts():
    # The bound decreases with dimension, and is strict already at n=7.
    assert 2**3 * 41**3 < 3**2 * 40**3
    assert 2**6 * 41**7 < 3**4 * 40**7
    # Count the triangle of indices in the other order.
    m = 65
    rows = 81 * sum(comb(12 + (2 * m - 2 * k) // 3, 12) for k in range(m + 1))
    cols = comb(13 + m, 13)
    assert (rows, cols, cols - rows) == (
        219_662_025_165_900, 220_495_674_290_430, 833_649_124_530)


if __name__ == "__main__":
    for length in range(2, 10):
        for twist in (-1, 1):
            cycle(length, twist)
    triangle()
    counts()
    print("Cycle signs, triangle equations, discriminant and dimension counts passed.")
