"""Exact finite tests for quadratic-tube.md. Run with leancap-run python3 -B."""
from itertools import combinations_with_replacement
from math import isqrt
from random import Random

P = 1000003


def orthogonalize(basis, lengths, x):
    # Unnormalized rational Gram--Schmidt reduced modulo P.
    for y, length in zip(basis, lengths):
        c = sum(a * b for a, b in zip(x, y)) * pow(length, -1, P) % P
        x = [(a - c * b) % P for a, b in zip(x, y)]
    length = sum(a * a for a in x) % P
    assert length
    basis.append(x)
    lengths.append(length)
    return x


def orthogonal(width, rng):
    basis, lengths = [[1] * width], [width]
    for _ in range(width - 1):
        orthogonalize(basis, lengths, [rng.randrange(P) for _ in range(width)])
    return basis[1:], lengths[1:]


def add(row, key, value):
    value = (row.get(key, 0) + value) % P
    if value:
        row[key] = value
    else:
        row.pop(key, None)


def insert(basis, row):
    # All label keys are tuples. Larger tuples first within each weight.
    while row:
        lead = max(row, key=lambda t: (len(t), t))
        c = row[lead]
        if lead not in basis:
            ic = pow(c, -1, P)
            basis[lead] = {k: (v * ic) % P for k, v in row.items()}
            return True
        for k, v in basis[lead].items():
            add(row, k, -c * v)
    return False


def tube(n, marked_rows, marked_positions):
    """Expand all the raw shift entries, without using the proof's row changes."""
    t = 2 * n - 1
    rng = Random(705 + n)
    e = [rng.randrange(1, P) for _ in range(n + t)]
    cube = [pow(x, 3, P) for x in e]
    frame, length = orthogonal(t, rng)
    scale = [[rng.randrange(1, P) for _ in range(n)] for _ in range(n)]
    inv9 = pow(9, -1, P)

    def col(i, j):
        c = (2 * min(i, j) if max(i, j) == n - 1 else i + j) % (n - 1)
        return 2 * c + int(i > j)

    def reduce_label(indices):
        counts = {}
        factor = 1
        for i, power in indices:
            if i in marks:
                factor *= pow(e[i], power, P)
            else:
                counts[i] = counts.get(i, 0) + power
        key = []
        for i, power in sorted(counts.items()):
            q, r = divmod(power, 3)
            factor *= pow(cube[i], q, P)
            if r:
                key.append((i, r))
        return tuple(key), factor % P

    marks = set(marked_rows) | {n + k for k in marked_positions}
    slots = [{(): 1}]
    for i in range(n):
        c = [0] * t
        for j in range(n):
            if i == j:
                continue
            for a, b in ((i, j), (j, i)):
                v, w = col(a, b), col(b, a)
                alpha = (-inv9 * length[w] * scale[b][a] ** 2 * cube[b]
                         * pow(length[v] * scale[a][b] * cube[a], -1, P)) % P
                c = [(x + alpha * y) % P for x, y in zip(c, frame[v])]
        for k in range(t):
            if i not in marked_rows and k not in marked_positions:
                continue
            for sign in (1, 2):
                lead = ((i, sign), (n + k, sign))
                key, coeff = reduce_label(lead)
                out = {}
                add(out, key, -c[k] * coeff)
                for j in range(n):
                    if j == i:
                        continue
                    for a, b, m in ((i, j, 3 - sign), (j, i, sign)):
                        key, coeff = reduce_label(lead + ((a, 1), (b, -1)))
                        add(out, key, -m * inv9 * scale[a][b] * frame[col(a, b)][k] * coeff)
                slots.append(out)
    basis = {}
    for x, y in combinations_with_replacement(slots, 2):
        row = {}
        for a, av in x.items():
            for b, bv in y.items():
                label, coeff = reduce_label(a + b)
                add(row, label, av * bv * coeff)
        assert insert(basis, row), (n, marked_rows, marked_positions, len(basis))
    dim = len(slots) - 1
    assert len(basis) == (dim + 1) * (dim + 2) // 2
    print(f"N={n}, J={marked_rows}, K={marked_positions}, {dim} slots, rank {len(basis)}")


def products(t, b, e):
    """Test (6) using the proof's block construction and a deleted band."""
    h, n = isqrt(t - 1) + 1, t - b
    m = 2 * h
    assert h - e - 2 > b + e and 2 * m < t - 1
    rng = Random(181 * t + b)
    basis, lengths = [[1] * n], [n]
    block = [i * h // n for i in range(n)]
    right = []
    for j in range(h):
        size = block.count(j)
        assert 2 <= size <= h
        y = [int(k == j) for k in block]
        y[block.index(j)] -= size
        right.append(orthogonalize(basis, lengths, y))
    for power in (1, 2):
        right.append(orthogonalize(basis, lengths, [k ** power for k in block]))
    left = [orthogonalize(basis, lengths, [rng.randrange(P) for _ in range(n)])
            for _ in range(h + e + 2)]
    basis[0], lengths[0] = [1] * t, t
    for v in basis[1:]:
        v.extend([0] * b)
    for side in (left, right):
        while len(side) < m:
            side.append(orthogonalize(basis, lengths, [rng.randrange(P) for _ in range(t)]))
    pivots = {}
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            if (i - j) % m < e:
                continue
            row = {(k,): x[k] * y[k] % P for k in range(n)}
            row.update({(k, l): x[k] * y[l] % P
                        for k in range(n, t) for l in range(n, t)})
            assert (sum(row[(k,)] for k in range(n))
                    + sum(row[(k, k)] for k in range(n, t))) % P == 0
            insert(pivots, {k: v for k, v in row.items() if v})
    assert len(pivots) == n + b * b - 1
    print(f"Block construction T={t}, b={b}, {e} missing per row and column, rank {len(pivots)}")


def graph():
    p = 43
    points = [(x, y) for x in range(25) for y in range(p)]
    lines = [(s, t) for s in range(23) for t in range(p)]
    seen = set()
    for s, t in lines:
        neighbors = [(x, (s * x + t) % p) for x in range(25)]
        for j, a in enumerate(neighbors):
            for b in neighbors[:j]:
                assert (a, b) not in seen
                seen.add((a, b))
    assert len(seen) == len(lines) * 25 * 12
    print(f"No four-cycle on {len(points)} points and {len(lines)} lines")


if __name__ == "__main__":
    products(103, 1, 2)
    products(171, 4, 3)
    graph()
    tube(12, (1, 9), (4,))
    tube(10, (2,), (1, 6))
