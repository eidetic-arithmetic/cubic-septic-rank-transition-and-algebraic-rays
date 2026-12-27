"""Finite instances for the supporting-cell threshold. Standard library only."""

from itertools import combinations, combinations_with_replacement, product
from math import comb, log, e


def top_matrix(n, t, b):
    # Two full-spark lists of length b, on opposite signs of
    # the same radical at each index. Work modulo a prime.
    prime = 1009
    labels = [(indices, signs) for indices in combinations(range(b), t)
              for signs in product((0, 1), repeat=t)]
    monomials = list(combinations_with_replacement(range(2*n), t))
    pivots = {}
    for indices, signs in labels:
        p = {(): 1}
        for i, sign in zip(indices, signs):
            tmp = {}
            for mon, val in p.items():
                for row in range(n):
                    key = tuple(sorted(mon + (n*sign + row,)))
                    tmp[key] = (tmp.get(key, 0) + val*pow(1+i+7*sign, row, prime)) % prime
            p = tmp
        # Coefficients in the polar form differ from these by fixed
        # nonzero column factors (multiplicities of equal indices).
        r = [p.get(mon, 0) for mon in monomials]
        for j, a in enumerate(r):
            if not a:
                continue
            if j not in pivots:
                pivots[j] = [v*pow(a, -1, prime) % prime for v in r]
                break
            r[:] = [(u-a*v) % prime for u, v in zip(r, pivots[j])]
    return len(pivots), len(monomials)


def coefficient_counts():
    # A finite instance of (5) much below the asymptotic range of
    # the theorem, with deliberately generous side lengths.
    n = 4000
    p, q = 630, 600
    m = p+q
    s = 2*m
    t = 8*m
    d = 2*p*q
    # Exact recurrence avoiding repeatedly taking enormous binomials.
    sums = [1]
    v = 1
    for h in range(1, t+1):
        v = v*2*(n-h+1)//h if h <= n else 0
        sums.append(sums[-1]+v)
    err = 1
    count = 0
    for r in range(2*s+1):
        count += err*sums[t-r]
        err = err*(d+r)//(r+1)
    count *= pow(3, m)*(s+1)
    trials = comb(d, t)
    assert 2*count < trials
    print("binary lengths of equations and products", count.bit_length(), trials.bit_length())
    for eps in (1., .3, .1, .01, .001):
        k = 5
        while (k-4)*log(1+eps) <= log(3)+4*log(e*k/4)+1:
            k *= 2
        print("excess, admissible multiplier", eps, k)


if __name__ == "__main__":
    for n, t in ((1, 4), (2, 2), (2, 3), (3, 3), (4, 2), (3, 4)):
        rank, cols = top_matrix(n, t, n+t-1)
        assert rank == cols
        if n > 1:
            lost, _ = top_matrix(n, t, n+t-2)
            assert lost < cols
        print(n, t, rank, "columns recovered")
    coefficient_counts()
