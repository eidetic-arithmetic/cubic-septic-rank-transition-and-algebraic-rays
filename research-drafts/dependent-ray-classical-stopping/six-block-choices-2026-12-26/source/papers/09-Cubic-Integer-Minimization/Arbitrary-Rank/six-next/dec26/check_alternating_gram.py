"""Exact linear checks for alternating-gram.md. Run with leancap-run python3 -B."""
from itertools import combinations
from random import Random
from sympy import Matrix, Rational as Q, ones, zeros, eye


def skew(m):
    return m - m.T


def budget(s):
    cells = [(i, j) for i in range(s) for j in range(s) if i != j]
    rc = Matrix([[int(k == i) for k in range(s)] +
                 [int(k == j) for k in range(s)] for i, j in cells])
    assert rc.to_DM().rank() == 2*s - 1
    w = eye(s)[:, 1:]
    w[0, :] = -ones(1, s-1)
    forms = []
    for i, j in combinations(range(s-1), 2):
        a = skew(w[:, i]*w[:, j].T)
        forms.append([a[t, u] for t, u in cells])
    f = Matrix(forms)
    assert f*rc == zeros(f.rows, 2*s)
    assert f.to_DM().rank() == f.rows == (s-1)*(s-2)//2
    assert (f.rows > 2*s+2) == (s >= 8)
    assert (f.rows > 4*s) == (s >= 11)
    return f.rows


def rectangle(n=32, s=8):
    t = 2*n-1
    # Helmert rows. The estimates only need orthogonality.
    u = Matrix(t-1, t, lambda i, j: 1 if j <= i else (-i-1 if j == i+1 else 0))
    lengths = [u[c, :].dot(u[c, :]) for c in range(t-1)]
    assert u*ones(t, 1) == zeros(t-1, 1)
    assert (u*u.T).is_diagonal()

    def index(i, j):
        a, b = sorted((i, j))
        col = a if b == n-1 else (a+b)*pow(2, -1, n-1) % (n-1)
        return 2*col + int(i > j)

    mask = {index(i, j) for i in range(s) for j in range(s) if i != j}
    rk = Random(261226)
    # Check identities after a rational specialization of the radicals.
    e = list(range(2, n+2))
    p = [Q(1, z**3) for z in e]
    scale = {(i, j): rk.randrange(1, 18) for i in range(n) for j in range(n) if i != j}
    c, equal, out, inc = [zeros(n, t-1) for _ in range(4)]
    for i, j in scale:
        a, b = index(i, j), index(j, i)
        z = scale[i, j]*Q(e[i], e[j])
        out[i, a] = inc[j, a] = z
        total = -Q(2, 9)*scale[j, i]**2*lengths[b]*p[i]/(p[j]*scale[i, j]*lengths[a])
        first = 1 if j < s <= i else 0 if i < s <= j else Q(1, 2)
        c[i, a], c[j, a] = first*total, (1-first)*total
        equal[i, a] = equal[j, a] = total/2
    assert all(c[i, a] == 0 for a in range(t-1) if a not in mask for i in range(s))
    ids = sorted(set(range(t-1)) - mask)
    assert (equal[1:s, ids] - ones(s-1, 1)*equal[[0], ids]).to_DM().rank() == s-1

    assert sum(lengths[k]*(c[i, k]*(out[i, k]+inc[i, k]) +
                           (out[i, k]**2+out[i, k]*inc[i, k]+inc[i, k]**2)/9)
               for i in range(n) for k in range(t-1)) == 0
    assert all(out[i, k]*inc[j, k] == 0 for i in range(s)
               for j in range(s) for k in ids)
    a, v, w = (z[:s, :]*u for z in (c, out, inc))
    first = -a - (2*v+w)/9
    second = -a - (v+2*w)/9
    total = 3*skew(first*second.T)
    assert total == skew((a+v/3)*(a+w/3).T)
    for k in ids:
        out[:s, k] = inc[:s, k] = zeros(s, 1)
    assert total == skew((a+out[:s, :]*u/3)*(a+inc[:s, :]*u/3).T)
    return n*(n-1), len(ids)


if __name__ == "__main__":
    print(sum(budget(s) for s in range(5, 15)), "independent alternating forms")
    print(*rectangle(), "oriented edges and omitted profile columns")
