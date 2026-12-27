"""Finite incidence checks for signed-classes.md. Uses only the standard library."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def add(left, right):
    return tuple((x + y) % 3 for x, y in zip(left, right))


def scale(c, v):
    return tuple(c * x % 3 for x in v)


def direction(v):
    return min(v, scale(-1, v))


def sign(c):
    return (0, 1, -1)[c % 3]


def system(columns):
    assert len(set(map(direction, columns))) == len(columns)
    slots = [(i, s) for i in range(len(columns)) for s in [-1, 1]]
    reps = defaultdict(list)
    for i, s in slots:
        reps[scale(s, columns[i])].append(((i, s),))
    for (i, s), (j, t) in combinations(slots, 2):
        if i != j:
            h = add(scale(s, columns[i]), scale(t, columns[j]))
            reps[h].append(((i, s), (j, t)))
    comparisons = defaultdict(list)
    counts = Counter()
    shapes = Counter()
    for h, group in reps.items():
        for first, second in combinations(group, 2):
            relation = dict(first)
            for i, s in second:
                relation[i] = sign(relation.get(i, 0) - s)
            assert all(relation.values()) and len(relation) in (3, 4)
            assert set(relation) == set(dict(first)) | set(dict(second))
            for triple in combinations(sorted(relation), 3):
                counts[triple] += 2
            comparisons[h].append(relation)
            shapes[len(first), len(second), len(relation)] += 1
    assert max(counts.values(), default=0) <= 1000
    return reps, comparisons, shapes


def check_quotient(data, images):
    reps, comparisons, _ = data
    classes = defaultdict(dict)
    for i, v in enumerate(images):
        if any(v):
            classes[direction(v)][i] = 1 if v == direction(v) else -1
    cancelled = 0
    for group in classes.values():
        for h, rep_list in reps.items():
            if any(all(i in group for i, _ in rep) and len(rep) == 2
                   for rep in rep_list):
                continue
            if any(any(i in group and not any(
                    j in group and s * group[i] == -t * group[j]
                    for j, t in rel.items())
                    for i, s in rel.items()) for rel in comparisons[h]):
                continue
            signs = [tuple(s * group[i] for i, s in rep if i in group)
                     for rep in rep_list]
            assert len(set(signs)) == 1
            if signs[0] and len(signs) > 1:
                cancelled += 1
    return cancelled


def main():
    # Exhaust all oriented class intersections with two representations,
    # allowing arbitrary signs on the four vertices and on the slots.
    allowed = 0
    for left, right in [((0,), (1, 2)), ((0, 1), (1, 2)), ((0, 1), (2, 3))]:
        support = sorted(set(left) | set(right))
        for signs in product((-1, 1), repeat=len(left) + len(right)):
            x = dict(zip(left, signs))
            y = dict(zip(right, signs[len(left):]))
            relation = [sign(x.get(i, 0) - y.get(i, 0)) for i in support]
            if not all(relation):
                continue
            for group in product(range(-1, 2), repeat=len(support)):
                if not any(group):
                    continue
                a = [s*group[i] for i, s in x.items() if group[i]]
                b = [s*group[i] for i, s in y.items() if group[i]]
                if max(len(a), len(b)) > 1:
                    continue
                values = [group[i]*relation[i] for i in support if group[i]]
                if all(-u in values for u in values):
                    assert a == b and len(a) == 1
                    allowed += 1
    print("Allowed sign patterns", allowed)

    # All shapes, including singleton references and overlapping pairs.
    columns = sorted({direction(v) for v in product(range(3), repeat=3) if any(v)})
    data = system(columns)
    assert set(data[2]) == {(1, 2, 3), (2, 2, 3), (2, 2, 4)}
    check_quotient(data, columns)
    for f in columns:
        check_quotient(data, [(sum(a*b for a, b in zip(f, v)) % 3,)
                              for v in columns])
        pivot = next(i for i, x in enumerate(f) if x)
        check_quotient(data, [add(v, scale(-v[pivot]*f[pivot], f))
                              for v in columns])
    print("Comparison shapes", dict(sorted(data[2].items())))

    # All paired columns and all possible signed comparisons. Kill the first
    # pair, so the remaining pairs each become a signed class.
    n = 12
    basis = [tuple(int(i == j) for j in range(n + 1)) for i in range(n + 1)]
    columns = [v for p in basis[1:] for v in (p, add(basis[0], scale(-1, p)))]
    data = system(columns)
    cancelled = check_quotient(data, [v[2:] for v in columns])
    assert cancelled >= 4*(n-1)*(n-2)
    print("Paired cancellations", cancelled)

    for delta in [Fraction(1, 2), Fraction(1, 4), Fraction(1, 50)]:
        k = -(-4 // delta)
        rho = delta / 8
        assert delta - 2*rho - Fraction(1, k + 1) >= delta / 2
    for p, t in product(range(-3, 4), repeat=2):
        u, v = -(2*p+t), -(p+2*t)
        assert (2*u-v, 2*v-u) == (-3*p, -3*t)


if __name__ == "__main__":
    main()
