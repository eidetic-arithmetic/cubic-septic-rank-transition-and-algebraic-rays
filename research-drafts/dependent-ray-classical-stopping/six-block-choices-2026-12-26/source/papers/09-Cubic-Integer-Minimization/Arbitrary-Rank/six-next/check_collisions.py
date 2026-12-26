"""Collision test and finite examples in the ternary code of norm blocks."""
from collections import defaultdict
from itertools import combinations, product
from fractions import Fraction as F


def add(x, y):
    return tuple((a+b) % 3 for a, b in zip(x, y))


def times(x, n):
    return tuple((a*n) % 3 for a in x)


def pm(x):
    return min(x, times(x, -1))


def collisions(columns):
    """All signed pair sums with at least two representations, up to sign."""
    seen = {times(x, sign) for x in columns for sign in (1, -1)}
    zero = (0,)*len(columns[0])
    if zero in seen or len(seen) != 2*len(columns):
        raise ValueError("A kernel word has weight one or two")
    q = defaultdict(list)
    for i, j in combinations(range(len(columns)), 2):
        for a, b in product([1, -1], repeat=2):
            z = add(times(columns[i], a), times(columns[j], b))
            if z in seen:
                raise ValueError("A kernel word has weight three")
            if z == pm(z):
                q[z].append((a*(i+1), b*(j+1)))
    return {z: edges for z, edges in q.items() if len(edges) > 1}


def cap_lines(colors):
    """Every unordered collinear triple of distinct projective colors."""
    colors = set(colors)
    lines = set()
    for x, y in combinations(colors, 2):
        for sign in (1, -1):
            z = pm(add(x, times(y, sign)))
            if z in colors:
                lines.add(tuple(sorted((x, y, z))))
    return lines


def independent(d):
    return [tuple(int(i == j) for j in range(d)) for i in range(d)]


def tree(attachments):
    roots = independent(1 + 2*len(attachments))
    columns = roots[:1]
    for i, old in enumerate(attachments):
        x, y = roots[1+2*i:3+2*i]
        columns.extend([x, y, add(columns[old], add(x, y))])
    return columns


def check():
    for length in range(1, 8):
        for attachments in ([0]*length, [3*i for i in range(length)],
                            [i for i in range(length)]):
            columns = tree(attachments)
            h = collisions(columns)
            assert len(h) == 3*length
            assert set(map(len, h.values())) == {2}
            assert not cap_lines(h)
    # The first six-block arrangements where the pair argument can interact.
    h = collisions(independent(4) + [(1, 1, 1, 0), (1, 1, 0, 1)])
    assert (len(h), len(cap_lines(h)), max(map(len, h.values()))) == (7, 4, 3)
    h = collisions(independent(4) + [(1, 1, 1, 0), (1, 2, 0, 1)])
    assert (len(h), len(cap_lines(h)), max(map(len, h.values()))) == (6, 2, 2)
    # Opposite orientations interchange the two entries in each block.
    for edges in h.values():
        assert len({abs(i) for edge in edges for i in edge}) == 4
        for x,y in product(range(-2, 3), repeat=2):
            cost = lambda p, q: p*p + p*q + q*q
            A = sum(F(1, 9*abs(i)) for edge in edges for i in edge)
            L = sum(sign*abs(i) for sign,edge in zip([1, -1], edges) for i in edge)
            assert x*(A*x*x + L*y)-y*(A*y*y+L*x) == A*(x**3-y**3)
            assert cost(x,y) == cost(y,x)
    print("Ternary collision test and checks on 21 trees and both six-block patterns passed.")


if __name__ == "__main__":
    check()
