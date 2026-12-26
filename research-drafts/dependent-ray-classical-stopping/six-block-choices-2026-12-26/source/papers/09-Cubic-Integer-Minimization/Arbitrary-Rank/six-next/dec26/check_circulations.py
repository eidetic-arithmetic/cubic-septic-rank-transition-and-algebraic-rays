"""Check every translation mode using the original ordered-edge equations.

Construct the symmetric arrays directly by their values on edges out
of the origin. The expected rank comes from the six-label orbit count.
"""

from itertools import combinations, product


P = 1009
omega = next(x for x in range(2, P) if pow(x, 3, P) == 1)
labels = list(product(range(3), repeat=3))
zero = labels[0]


def dot(g, i):
    return sum(x*y for x, y in zip(g, i)) % 3


def subtract(i, j):
    return tuple((x-y) % 3 for x, y in zip(i, j))


def sign(i):
    return min(i, subtract(zero, i))


reps = [g for g in labels if g < subtract(zero, g)]
slots = {g: i for i, g in enumerate(reps)}


def rank(rows):
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = [x*pow(row[j], -1, P) % P for x in row]
                break
            row = [(x-row[j]*y) % P for x, y in zip(row, pivots[j])]
    return len(pivots)


def expected(d, weights):
    if d == zero:
        return len(reps)
    seen = set()
    for b in reps:
        if sign(d) == b:
            continue
        orbit = frozenset(sign(subtract(b, a))
                          for a in (zero, d, subtract(zero, d)))
        assert len(orbit) == 3
        if len({weights[g] for g in orbit}) < 3:
            seen.add(orbit)
    return len(seen)


def dimensions(weights):
    c = {(i, j, k): sum(w for g, w in weights.items()
                         if len({dot(g, i), dot(g, j), dot(g, k)}) == 3)
         for i in reps for j in [zero] for k in labels if k not in (i, j)}
    total = 0
    for d in labels:
        def entry(i, j):
            g = subtract(j, i)
            start = i if sign(g) == g else j
            return slots[sign(g)], pow(omega, dot(d, start), P)

        for i, j in combinations(labels, 2):
            assert entry(i, j) == entry(j, i)

        rows = []
        for i in reps:
            row = [0]*len(reps)
            for k in labels:
                if k in (i, zero):
                    continue
                a, x = entry(i, k)
                b, y = entry(zero, k)
                row[a] += c[i, zero, k]*x
                row[b] -= c[i, zero, k]*y
            rows.append([x % P for x in row])
        dim = len(reps)-rank(rows)
        assert dim == expected(d, weights)
        total += dim
    return total


if __name__ == "__main__":
    values = [dimensions({g: 1+i % m for i, g in enumerate(reps)})
              for m in (1, 2, 4, 7, 13)]
    assert values[0] == 117 and values[-1] == 13
    print("All 135 modes agree. Total dimensions", values)
