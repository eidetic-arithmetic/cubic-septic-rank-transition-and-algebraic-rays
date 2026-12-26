"""Exact examples for witt-affine.md and witt-model.md.

Use the smooth degree-four intersection
  T² + X² − Y² − Z² = T² + 4X² − 2Y² − 3Z² = 0.
Include two redundant equations to test the extra second-slot constraints.
The tests exercise identities and bounds. The proofs are in the notes.
"""
from itertools import product
from math import comb, isqrt


def parameter_checks():
    # Each numerical gap is affine in p or independent of p.
    for d in list(range(2, 513)) + [2 * (3 ** s) ** 2 + 1 for s in range(4, 21)]:
        ell = 10 * d
        g = ell + 6 * d + 8
        k = 4 * g
        assert k >= max(8, 2 * g, d)
        assert min(g - 1 - d - ell, g - 2 - ell,
                   2 * g - 1 - d - ell, 2 * g - 2 - ell) >= 4 * d + 4
        gap = lambda p: ell * (p - 1) - 2 * (p + (2 * p - 2) * d)
        assert gap(k + 2) > gap(k + 1) > 2
    for n in range(3, 513):
        assert 2 * n ** 2 - 2 >= 2 * n * (n - 1) - 1
        assert comb(5 * n + 2, 2) > 10 * n ** 2


def monomials(total, n=4):
    if n == 1:
        yield (total,)
        return
    for i in range(total + 1):
        for rest in monomials(total - i, n - 1):
            yield (i,) + rest


r = (1, 1, -1, -1)
s = (1, 4, -2, -3)
rows = (r, s, tuple(x+y for x,y in zip(r,s)), tuple(2*x-y for x,y in zip(r,s)))


def rank_check(p):
    # Compare the degree-4d rank of the four forms with the pencil algebra.
    pivots = {}
    for row, a in product(rows, monomials(6)):
        v = {tuple(x + 2 * (i == j) for j,x in enumerate(a)): c % p
             for i,c in enumerate(row) if c % p}
        while v:
            u = max(v)
            if u not in pivots:
                z = pow(v[u], -1, p)
                pivots[u] = {j:z*c % p for j,c in v.items()}
                break
            z = v[u]
            for j,c in pivots[u].items():
                w = (v.get(j,0) - z*c) % p
                if w:
                    v[j] = w
                else:
                    v.pop(j, None)
    assert len(pivots) == comb(11,3) - 4 * 8

    # Hilbert function after passing to f_j^p. Compare the residue
    # decomposition of (8) to that of the complete intersection.
    def h(m):
        return comb(m+3,3) if m >= 0 else 0
    def bounded_monomials(m):
        return sum((-1)**j * comb(4,j) * h(m - p*j) for j in range(5))
    for m in range(12*p, 14*p):
        expected = h(m) - 2*h(m-2*p) + h(m-4*p)
        actual = sum(bounded_monomials(j) * 4 * ((m-j)//p)
                     for j in range(m % p, 4*p, p))
        assert expected == actual

    # F_3 = F_1+F_2 contributes a nonzero nilpotent carry to the
    # second slots even modulo (f_1^p,f_2^p). In the squares of the
    # coordinates, f_1,f_2 are two independent linear variables.
    assert all(comb(p,i) % p == 0 and (comb(p,i)//p) % p != 0
               for i in range(1,p))


def value(row, a):
    return sum(c*x*x for c,x in zip(row, a))


def tests_over_prime(p):
    assert all(p % i for i in range(2, isqrt(p)+1))
    rank_check(p)
    roots = [[] for _ in range(p)]
    for i in range(p):
        roots[i*i % p].append(i)

    count = infinity = 0
    for t,x in [(0,1)] + [(1,i) for i in range(p)]:
        for y,z in product(roots[(2*t*t-x*x) % p], roots[(2*x*x-t*t) % p]):
            a = (t,x,y,z)
            assert all(value(row,a) % p == 0 for row in rows)
            count += 1
            if not t:
                infinity += 1
                assert x*y*z % p
            jac = [[2*c*b % p for c,b in zip(row[1:],a[1:])] for row in rows]
            i,j = next((i,j) for i,j in ((0,1),(0,2),(1,2))
                       if (jac[0][i]*jac[1][j] - jac[0][j]*jac[1][i]) % p)
            det = (jac[0][i]*jac[1][j] - jac[0][j]*jac[1][i]) % p
            w = [pow(v,p,p*p) for v in a]
            eta = [value(row,w)//p % p for row in rows]
            free = 3 - i - j
            for u in range(p):
                b,c = [(-eta[h] - jac[h][free]*u) % p for h in range(2)]
                slots = [u]*3
                slots[i] = (b*jac[1][j]-c*jac[0][j])*pow(det,-1,p) % p
                slots[j] = (c*jac[0][i]-b*jac[1][i])*pow(det,-1,p) % p
                # Equation (2) and the actual ring W_2(F_p) = Z/(p^2).
                assert all((e+sum(g*v for g,v in zip(grad,slots))) % p == 0
                           for e,grad in zip(eta,jac))
                lift = [w[0]] + [b+p*v for b,v in zip(w[1:],slots)]
                assert all(value(row,lift) % (p*p) == 0 for row in rows)
    assert count and infinity == 4
    print(f"p={p}: {count} rational points, {p*count} two-slot lifts")


def differential_check(p):
    # Formal chart x=1+t, y^2=2-x^2, z^2=2x^2-1 around (1,1,1).
    # Work modulo t^(p+1) and use u_x=0. Assert (5) to order p.
    size = p+1
    def mul(a,b,m):
        out = [0]*size
        for i,v in enumerate(a):
            if v:
                for j in range(size-i):
                    out[i+j] += v*b[j]
        return [v % m for v in out]

    def power(a,n,m):
        if not n:
            return [1] + [0]*(size-1)
        b = power(a,n//2,m)
        b = mul(b,b,m)
        return mul(b,a,m) if n % 2 else b

    def derivative(a):
        return [i*a[i] % p for i in range(1,size)] + [0]

    x = [1,1] + [0]*(size-2)
    xp = power(x,p,p*p)
    xp2 = mul(xp,xp,p*p)
    for c in [-1,2]:
        # y^2 = 1 + c(x^2 - 1) gives the two equations separately.
        target = [1,2*c,c] + [0]*(size-3)
        y = [1] + [0]*(size-1)
        for i in range(1,size):
            y[i] = ((target[i]-sum(y[j]*y[i-j] for j in range(1,i)))
                    * pow(2,-1,p)) % p
        yp = power(y,p,p*p)
        yp2 = mul(yp,yp,p*p)
        eta = [b-c*a-(1-c)*(i==0) for i,(a,b) in enumerate(zip(xp2,yp2))]
        assert all(v % p == 0 for v in eta)
        # y^p = 1 modulo t^p, so the inverse is one to required order.
        u = [-v//p * pow(2,-1,p) % p for v in eta]
        u[p] = (u[p] - (yp[p] % p)*u[0]) % p
        left = mul(power(y,p-1,p), derivative(y), p)
        du = derivative(u)
        left = [(a+b) % p for a,b in zip(left,du)]
        right = mul(power(derivative(y),p,p), power(x,p-1,p), p)
        assert left[:p] == right[:p]
        assert du[p-1] == 0 and left[p-1] == c % p


if __name__ == "__main__":
    parameter_checks()
    for prime in (17, 41, 193):
        tests_over_prime(prime)
        differential_check(prime)
    print("Witt form, saturation, lifting, differential and numerical checks passed")
