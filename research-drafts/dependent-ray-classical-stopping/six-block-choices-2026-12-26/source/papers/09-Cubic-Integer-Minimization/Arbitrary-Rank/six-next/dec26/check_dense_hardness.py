"""Exact arithmetic for dense-hardness.md, including the odd denominators."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import lcm, prod


def check(v, edges, weights):
    assert all(0 <= i < j < v for i, j in edges)
    colors = []
    for i in range(v):
        used = {colors[j] for j in range(i) if (j, i) in edges}
        colors.append(next(c for c in product(range(2), repeat=2) if c not in used))
    s = 3
    while 3 ** (s - 3) < v:
        s += 1
    primes = (5, 7, 11, 13, 17, 19)[:s]
    assert len(primes) == s
    zero = (0,) * s
    vertices = [(1,) + b + t for b, t in zip(colors, product(range(3), repeat=s - 3))]
    neg = lambda a: tuple(-i % 3 for i in a)
    add = lambda a, b: tuple((i+j) % 3 for i, j in zip(a, b))
    blocks = vertices[:]
    for a in product(range(3), repeat=s):
        if a != zero and a not in blocks and neg(a) not in blocks:
            blocks.append(a)
    r = len(blocks)
    assert 2*r+1 == 3**s
    exps = {zero: zero}
    for a in blocks:
        exps[a] = a
        exps[neg(a)] = tuple(2*i for i in a)
    m = {a: prod(p**i for p, i in zip(primes, a)) for a in blocks}

    @lru_cache(None)
    def pair(a, b):
        h = add(a, b)
        powers = [z-x-y for x, y, z in zip(exps[a], exps[b], exps[h])]
        assert all(x % 3 == 0 for x in powers)
        return h, prod(F(p)**(x//3) for p, x in zip(primes, powers))

    slots = [a for a in exps if a != zero]
    J = 2 * (max(weights) + 1)
    P, Q = defaultdict(F), defaultdict(F)
    graph = {(vertices[i], vertices[j]) for i, j in edges}
    for a, b in combinations(slots, 2):
        if a == neg(b):
            continue
        h, factor = pair(a, b)
        u = neg(h)
        j, square = pair(u, u)
        assert j == h
        Q[a, b] += 1
        Q[u, u] -= factor / square
        if (a, b) in graph:
            assert u not in vertices
            P[a, b] += 1
            P[u, u] -= factor / square
    norm = lambda f: sum(map(abs, f.values()))
    K = int(64*norm(Q))+1
    eps = F(2, 2*K+1)
    R = {i: J*P[i] + eps*Q[i] for i in Q}
    assert sum(R[a, b] > 0 for a, b in R if a != b) == 2*r*(r-1)
    values, D = defaultdict(F), {a: defaultdict(F) for a in slots}
    for (a, b), coeff in R.items():
        h, f = pair(a, b)
        values[h] += f * coeff
        D[a][h] += f * coeff
        D[b][h] += f * coeff
    assert not any(values.values())

    # Clear denominators once for the full convolution in (1).
    base = lcm(*(x.denominator for row in D.values() for x in row.values()))
    factors = [[pair(a, b) for b in slots] for a in slots]
    mult = lcm(*(x.denominator for row in factors for _, x in row))
    factors = [[(h, int(x*mult)) for h, x in row] for row in factors]
    sqnum = defaultdict(int)
    for t in blocks:
        d = [int(base*D[t][h]) for h in slots]
        e = [int(base*D[neg(t)][h]) for h in slots]
        for i, row in enumerate(factors):
            for j, (h, f) in enumerate(row):
                sqnum[h] += f * (d[i]*(d[j]+e[j]) + e[i]*e[j])
    squares = defaultdict(F, {h: F(z, 9*mult*base**2) for h, z in sqnum.items()})
    S = int(100*(1+max(weights)+J*norm(P))+128*norm(squares))*2+1
    coeff = {neg(a): (1+F(w, S*m[a]))/3 for a, w in zip(vertices, weights)}
    grad = defaultdict(F)
    for (a, b), c in R.items():
        grad[a] += c * coeff.get(b, 0)
        grad[b] += c * coeff.get(a, 0)
    A = 10 + S*sum(8*(1+t+t*t+3*t) for t in m.values()) + int(norm(R))
    B = 2*(10+int(128*norm(grad))+16*A*(1+20*A))+1
    L = {a: squares[a]/S - grad[a]/B for a in exps}
    assert norm(L) < F(1, 64) and norm(Q)*eps < F(1, 64)
    assert all(x.denominator % 2 and x.numerator % 2 == 0
               for x in list(L.values()) + list(R.values()))
    for a in vertices:
        shift = coeff[neg(a)]/B
        assert (3*S*m[a]*shift*B == S*m[a] + weights[vertices.index(a)])
    scale = lcm(*(x.denominator for x in list(R.values())+list(L.values())))
    scale *= 9*B*B*S*prod(m.values())
    assert scale % 2

    def cost(y):
        aux = {a: 0 for a in exps}
        aux.update(zip(vertices, y))
        base = sum(S*m[a]*(k**3-k)-w*k for a, w, k in zip(vertices, weights, y))
        return base + sum(R[a,b]*aux[a]*aux[b] for a,b in R if aux[a] and aux[b]) + sum(
            L[a]*k for a,k in aux.items() if k)

    optimum = max(sum(w*k for w,k in zip(weights, y))
                  for y in product(range(2), repeat=v)
                  if not any(y[i]*y[j] for i,j in edges))
    actual = min((cost(y), y) for y in product(range(3), repeat=v))
    z, y = actual
    assert round(-z) == optimum
    assert (scale*z).denominator == 1 and (scale*z) % 2 == optimum % 2
    assert max(y) <= 1 and not any(y[i]*y[j] for i,j in edges)
    assert sum(w*k for w,k in zip(weights, y)) == optimum
    print(f"{r} blocks, {2*r*(r-1)} positive crosses, optimum weight {optimum}")
    pair.cache_clear()


if __name__ == "__main__":
    check(2, [(0,1)], [7, 8])
    check(3, list(combinations(range(3),2)), [2**36, 2**36+1, 2**36-2])
    check(4, list(combinations(range(4),2)), [1, 7, 2, 4])
