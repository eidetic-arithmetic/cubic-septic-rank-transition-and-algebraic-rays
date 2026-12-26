"""Exact isotropic columns, mixed-term cancellations and exponents."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, gcd
from random import Random

from check_cartesian import determinant, dot, primes, reduce_label


def primitive(v):
    g = gcd(*v)
    assert g
    return [x // g for x in v]


def pairing(v, w):
    split = len(v) // 2
    return (v[0]*w[1] + v[1]*w[0] + dot(v[2:split], w[2:split])
            - dot(v[split:], w[split:]))


def columns(n):
    rng = Random(202612261)
    t, h = 4*n+2, 2*n-2
    half = t // 2
    u = [[int(k in (i, i+half)) - int(k in (2, 2+half))
          for k in range(t)] for i in range(3, half)]
    assert len(u) == h
    for _ in range(h+1):
        w = [rng.randrange(-3, 4) for k in range(t)]
        for i in (0, half):
            w[i] = -sum(w[i+1:i+half])
        a = pairing(w, w)
        assert a
        u = [primitive([a*x - 2*pairing(w, v)*y for x, y in zip(v, w)])
             for v in u]
    for i, v in enumerate(u):
        for other in u[:i]:
            a, b = dot(other, other), dot(other, v)
            v = primitive([a*x - b*y for x, y in zip(v, other)])
        u[i] = v
    # A final Euclidean reflection within the resulting plane.
    w = [sum((j+1)*v[k] for j, v in enumerate(u)) for k in range(t)]
    a = dot(w, w)
    u = [primitive([a*x - 2*dot(w, v)*y for x, y in zip(v, w)])
         for v in u]
    assert all(sum(v) == 0 for v in u)
    assert all(dot(v, w) == 0 for v, w in combinations(u, 2))
    space = u + [[1]*t]
    assert all(pairing(v, w) == 0 for v in space for w in space)
    count = 0
    for l in range(1, h+1):
        for rows in combinations(range(t), l):
            for cols in combinations(u, l):
                assert determinant([[v[k] for v in cols] for k in rows])
                count += 1
    assert count == comb(t+h, h)-1
    return u, count


def neutral(n, cols):
    """Compute both cancellations by radical labels, and all shift profiles."""
    t = 4*n + 2
    stream = primes()
    pi = [next(stream) for _ in range(n)]
    rho = [next(stream) for _ in range(t)]
    u = {}
    for i, j in permutations(range(n), 2):
        color = (i if j == n-1 else j if i == n-1
                 else (i+j)*pow(2, -1, n-1) % (n-1))
        u[i, j] = cols[2*color + int(i > j)]
    for i in range(n):
        assert len({tuple(v) for e, v in u.items() if i in e}) == len(cols)
    scale = {(i, j): 1+5*i+2*j for i, j in u}
    c = [[Q(0)]*t for i in range(n)]
    for (i, j), v in u.items():
        rev = u[j, i]
        value = -Q(scale[j, i]**2*dot(rev, rev)*pi[i],
                   9*scale[i, j]*pi[j]*dot(v, v))
        for k in range(t):
            c[i][k] += value*v[k]
            c[j][k] += value*v[k]
    quad, drift, slots = defaultdict(Q), defaultdict(Q), defaultdict(list)
    for (i, j), v in u.items():
        for k in range(t):
            a, b = (pi[i], rho[k]), (pi[j], rho[k])
            key, den = reduce_label(a, b, b)
            value = Q(scale[i, j]*v[k]*pi[j]*rho[k], den)
            quad[key] += value
            slots[i, k].append((1, key, value))
            slots[j, k].append((2, key, value))
    for (i, k), entries in slots.items():
        assert len(entries) == 2*(n-1)
        for power, key, x in entries:
            drift[key] += c[i][k]*x
            for other, key2, y in entries:
                result, den = reduce_label(key, key2)
                drift[result] += x*y/(9*den*(1 if power == other else 2))
    assert not any(quad.values()) and not any(drift.values())
    for v in c:
        assert not sum(v)
        for w in c + cols + [[1]*t]:
            assert pairing(v, w) == 0


if __name__ == "__main__":
    assert (1 + 15*Q(1, 1000))/16 < Q(1, 15)
    assert Q(1, 2)-Q(6, 15) == Q(1, 10)
    n = 4
    cols, count = columns(n)
    neutral(n, cols)
    print(f"Checked {count} minors, isotropy, orthogonality, translations,"
          " both radical cancellations and exponent gap.")
