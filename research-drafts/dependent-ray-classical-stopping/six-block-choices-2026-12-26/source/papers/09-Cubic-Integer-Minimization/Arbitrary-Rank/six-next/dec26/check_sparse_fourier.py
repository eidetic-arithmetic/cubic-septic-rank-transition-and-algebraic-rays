"""Exact checks for sparse-fourier.md. Run with python3 -B check_sparse_fourier.py."""

from itertools import combinations, product


def dot(x, y):
    return sum(a*b for a, b in zip(x, y)) % 3


def minus(x, y):
    return tuple((a-b) % 3 for a, b in zip(x, y))


def check_weighted_identity():
    v = list(product(range(3), repeat=4))
    zero = v[0]

    def neg(x):
        return minus(zero, x)

    # U' is a plane in U = {x[3] = 0}. Its translates by D are disjoint.
    small = [x for x in v if x[2:] == (0, 0)]
    d1, d2 = (1, 0, 1, 0), (2, 1, 1, 1)
    w = {zero: 13, d1: 2, neg(d1): 2, d2: -3, neg(d2): -3}
    assert len({minus(i, x) for i in small for x in w}) == len(small)*len(w)
    assert minus(d1, d2) not in w

    def weight(g):
        if g[:3] == (0, 0, 0):
            return 201
        return sum(a*(2 if dot(g, x) == 0 else -1) for x, a in w.items()) // 2

    weights = {g: weight(g) for g in v if g < neg(g)}
    assert min(weights.values()) > 0 and len(set(weights.values())) > 3
    readings = {(g, l): dot(g, l) for g in weights for l in v}

    count = 0
    for i, j in combinations(small, 2):
        k = minus(neg(i), j)
        for l in v:
            c = sum(a for g, a in weights.items()
                    if len({readings[g, x] for x in (i, j, l)}) == 3)
            rhs = (w[zero] + 2*w.get(minus(k, l), 0) - w.get(minus(i, j), 0)
                   - w.get(minus(i, l), 0) - w.get(minus(j, l), 0))
            assert 9*c == len(v)*rhs
            # Coefficients in 2(B_k(P_i)-B_k(P_j))-B_j(P_i)+B_i(P_j).
            def coefficient(p, q):
                if l == p:
                    return 0
                return (w[zero] + sum(a*(2*(minus(k, x) == l)
                        - (minus(q, x) == l) - (minus(p, x) == l))
                        for x, a in w.items()))

            assert rhs == coefficient(i, j) == coefficient(j, i)
            count += 1
    print("weighted identities and two endpoint coefficients", count)


def signed_sums():
    def oriented(ab, bc, ca):
        return ab[0]-ca[0], bc[1]-ab[1], ca[2]-bc[2]

    zero = (0, 0, 0)
    for x, y, z in product(range(-3, 4), repeat=3):
        ab, bc, ca = (x, y, 0), (0, y, z), (x, 0, z)
        assert oriented(ab, bc, ca) == zero
        assert oriented(zero, (0, y, -z), (-x, 0, -z)) == (x, y, 0)
        u = oriented(ab, zero, zero)
        v = oriented(zero, bc, zero)
        assert tuple(i+2*j+k for i, j, k in zip((x, y, z), u, v)) == (3*x, 0, 0)
        # The line labels, in contrast with the vectors, are ternary.
        a, b, c = (1, 0, 0), (0, 1, 0), (0, 0, 1)
        assert minus(minus(a, b), minus(b, c)) == (1, 1, 1)
    print("signed sums passed")


def check_counts():
    assert 6*11**21 < 12**21
    for ell in range(2, 28):
        for e in range(1, 3001):
            f = e//ell
            assert (e-f-1)//(ell-1) <= f
    for b in range(1, 301):
        r = 1
        while r <= 4*b:
            r *= 3
        m = r*(3*b+1)
        assert 4*b < r <= 12*b and m <= 48*b*b
        d = m
        steps = 0
        while d:
            p = (d+3)//4
            assert 4*(d-p) <= 3*d
            assert (3*d-p)//3 == 11*d//12
            d = 11*d//12
            steps += 1
        assert 6**steps <= 6*m**21
    print("slicing, dimension drop and growth bounds passed")


if __name__ == "__main__":
    check_weighted_identity()
    signed_sums()
    check_counts()
