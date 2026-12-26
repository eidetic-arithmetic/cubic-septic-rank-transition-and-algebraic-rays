"""Finite checks for inertia-triples.md.

Work over the residue field F_7, which contains both primitive cube
roots. The outer-variation calculation uses direct cubic coefficients
and all ordered pairs, without the Fourier identity in the proof.
"""

from itertools import combinations, product


p = 7
zeta = 2
labels = list(product(range(3), repeat=3))
zero = labels[0]
h = (1, 0, 0)
reps = [g for g in labels if g < tuple(-a % 3 for a in g)]


def dot(g, i):
    return sum(x*y for x, y in zip(g, i)) % 3


def rank(rows):
    pivots = {}
    for raw in rows:
        row = [x % p for x in raw]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = [x*pow(row[j], -1, p) % p for x in row]
                break
            row = [(x-row[j]*y) % p for x, y in zip(row, pivots[j])]
    return len(pivots)


def local():
    assert pow(zeta, 3, p) == 1 and zeta != 1
    for r in (1, 2):
        rho = pow(zeta, r, p)
        assert (-rho) % p not in (1, p-1)
        for e in (0, 1, 2):
            # A pole coefficient with valuation e + 2r and
            # three leading parameter differences 1, rho, rho^2.
            a = pow(zeta, e+2*r, p)
            u = a
            w = a*a*pow(-rho*rho, -2, p) % p
            assert (w-u*pow(zeta, e+r, p)) % p == 0
            if e:
                assert (pow(zeta, e, p)*u+pow(zeta, -e, p)*w) % p
            else:
                ratio = (zeta*u+zeta**2*w)*pow(zeta**2*u+zeta*w, -1, p)
                assert ratio % p in ((-2) % p, -pow(2, -1, p) % p)
    for x, y, z in product((-2, -pow(2, -1, p)), repeat=3):
        assert (x*y*z) % p != 1


def test_arrays(weights):
    pairs = list(combinations(labels, 2))
    phases = {g: {i: dot(g, i) for i in labels} for g in reps}
    coeff = {(i, j, k): sum(w for g, w in weights.items()
                              if len({phases[g][v] for v in (i, j, k)}) == 3)
             for i, j in pairs for k in labels if k not in (i, j)}
    triples = sorted({i[1:] for i in labels})
    ref = {t: triples[(r+1) % len(triples)] for r, t in enumerate(triples)}

    for e in (1, 2):
        # A free pair of inner entries per triple in phase e,
        # plus the first outer terms with one reference triple zero.
        keys = [(t, sign) for t in triples for sign in (1, 2)]
        keys += [(i, j) for j in triples for i in triples
                 if i not in (j, ref[j])]
        index = {k: r for r, k in enumerate(keys)}

        def apply(row, i, k, c):
            if i[1:] == k[1:]:
                key = (i[1:], (k[0]-i[0]) % 3)
                row[index[key]] += c*pow(zeta, e*i[0], p)
            elif i[1:] != ref[k[1:]]:
                key = (i[1:], k[1:])
                row[index[key]] += c*pow(zeta, e*k[0], p)

        rows = []
        for i, j in pairs:
            row = [0]*len(keys)
            for k in labels:
                if k in (i, j):
                    continue
                apply(row, i, k, coeff[i, j, k])
                apply(row, j, k, -coeff[i, j, k])
            rows.append(row)
        assert rank(rows) == len(keys) == 81


if __name__ == "__main__":
    local()
    for weights in ({g: 1 for g in reps},
                    {g: (1+sum(g)) % p if g[0] else 0 for g in reps}):
        assert all(w for g, w in weights.items() if g[0])
        assert sum(w for g, w in weights.items() if g[0]) % p
        test_arrays(weights)
    print("Both inertia phases have full rank 81 for both weight rules.")
