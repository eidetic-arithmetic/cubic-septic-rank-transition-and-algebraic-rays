"""Exhaustive binary support check for three pairs. Run with python3 -B."""
from collections import Counter
from itertools import combinations, product


def edge(i, j):
    # x(-j,-i) = -x(i,j).
    return (i, j) if abs(i) < abs(j) else (-j, -i)


slots = tuple((i*u, j*v) for i, j in combinations((1, 2, 3), 2)
              for u, v in product((1, -1), repeat=2))
triples = tuple(product((1, -1), (2, -2), (3, -3)))


def check(active):
    def hit(i, j):
        return edge(i, j) in active

    def cycle(i, j, k):
        return hit(i, j) and hit(j, k) and hit(k, i)

    # At the reverse of an active edge with no reverse, a cycle is required.
    # Subtracting the two edge equations requires a cycle in some orientation.
    for i, j in active:
        k = 6-abs(i)-abs(j)
        if any(cycle(i, j, t) for t in (k, -k)):
            continue
        if not hit(j, i) or not any(cycle(j, i, t) for t in (k, -k)):
            return "edge"

    for i, j, k in triples:
        if sum([hit(i, j) and hit(i, k), hit(j, i) and hit(j, k),
                hit(k, i) and hit(k, j)]) == 1:
            return "triple"

    # Try all choices of ordered pairs with w_j = 2*w_i. A directed
    # cycle is impossible for positive weights. Only necessity is used.
    doubles = set()
    linked = []
    for i, j, k in [(1, 2, 3), (2, 3, 1), (3, 1, 2)]:
        for t in (i, -i):
            left = hit(t, j) and hit(t, -j)
            right = hit(t, k) and hit(t, -k)
            if left and right:
                linked.append((i, j, k))
            elif left or right:
                doubles.add((i, j if left else k))
    for i, j, k in linked:
        if (i, j) in doubles or (i, k) in doubles:
            doubles.update([(i, j), (i, k)])
    if any((j, i) in doubles or ((i, 6-i-j) in doubles and (j, 6-i-j) in doubles) or
           ((j, 6-i-j) in doubles and (6-i-j, i) in doubles)
           for i, j in doubles):
        return "weights"

    if len(active) == len(slots):
        return "full"
    for i, j, k in triples:
        triangle = {edge(a, b) for a, b in
                    [(i, j), (j, k), (k, i), (j, i), (k, j), (i, k)]}
        if active <= triangle:
            return "triangle"
    raise AssertionError(active)


if __name__ == "__main__":
    counts = Counter(check({e for e, hit in zip(slots, bits) if hit})
                     for bits in product((0, 1), repeat=12) if any(bits))
    print(counts)


def coefficient_test():
    """Verify the three families directly against the slot squares."""
    import sympy as S
    e = [None, (1, 0, 0), (0, 1, 0), (0, 0, 1)]

    def vec(i):
        return tuple(a if i > 0 else -a for a in e[abs(i)])

    def total(*indices):
        return tuple(sum(c) % 3 for c in zip(*(vec(i) for i in indices)))

    def label(i, j):
        return total(i, -j)

    y = S.symbols("y:12")
    w = [0] + list(S.symbols("w:3"))
    d = [0] + list(S.symbols("d:3"))

    def x(i, j):
        return (1 if abs(i) < abs(j) else -1) * y[slots.index(edge(i, j))]

    degree = [label(i, j) for i, j in slots]
    forms = {i: sum(x(i, j) for j in (-3, -2, -1, 1, 2, 3)
                    if abs(j) != abs(i)) for i in (-3, -2, -1, 1, 2, 3)}
    W = 0
    for i in range(1, 4):
        A, B = forms[i], forms[-i]
        W += w[i]*(A*A-A*B+B*B)+d[i]*(A-B)
    parts = {}
    for powers, coefficient in S.Poly(W, *y).terms():
        key = tuple(sum(t*v[k] for t, v in zip(powers, degree)) % 3
                    for k in range(3))
        parts[key] = parts.get(key, 0) + coefficient*S.prod(
            a**b for a, b in zip(y, powers))
    for i, j, k in triples:
        a, b, c = w[abs(i)], w[abs(j)], w[abs(k)]
        expected = 2*(a*x(i, j)*x(i, k)+b*x(j, i)*x(j, k)+c*x(k, i)*x(k, j))
        assert S.expand(parts[total(-i, -j, -k)]-expected) == 0
        for i, j, k in ((i, j, k), (j, k, i), (k, i, j)):
            a, b, c = w[abs(i)], w[abs(j)], w[abs(k)]
            expected = ((2*a-b)*x(i, j)*x(i, -j)
                        +(2*a-c)*x(i, k)*x(i, -k))
            assert S.expand(parts[total(-i)]-expected) == 0
            linear = S.sign(i)*d[abs(i)] + S.sign(j)*d[abs(j)]
            expected = ((a+b)*x(i, j)**2+linear*x(j, i)
                        +c*(x(j, k)*x(k, i)+x(j, -k)*x(-k, i)))
            assert S.expand(parts[label(j, i)]-expected) == 0


if __name__ == "__main__":
    coefficient_test()
    print("Slot coefficients passed.")
