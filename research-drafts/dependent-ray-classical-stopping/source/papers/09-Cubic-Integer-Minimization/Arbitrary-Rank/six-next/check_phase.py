"""Exact polynomial checks for the unit phase proof. Requires SymPy."""
import itertools
import sympy as S

h, t, w = S.symbols("h t w")
A, B, C, D, E, F = S.symbols("A B C D E F")
u = S.symbols("u:3")
v = S.symbols("v:3")
i3 = range(3)
pairs = tuple(itertools.combinations(i3, 2))
ordered = tuple(itertools.permutations(i3, 2))
cyc = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
half = S.Rational(1, 2)


def polynomials(u, v, t):
    n = S.prod(u)
    p = S.prod(v)
    U, V = sum(u), sum(v)
    su = sum(u[i]*u[j] for i, j in pairs)
    sv = sum(v[i]*v[j] for i, j in pairs)
    same = sum(u[i]*v[i] for i in i3)
    cross = sum(u[i]*v[j] for i, j in ordered)
    a = sum(u[i]*u[j]*v[k] for i, j, k in cyc)
    b = sum(u[i]*v[j]*v[k] for i, j, k in cyc)
    r = (-9*h*(h+1)*U + 6*h*sum(x*x for x in u)
         + half*3*h*(3*h-1)*su - 6*h*t*V
         - sum(x**3 for x in u+v) - t**3 - 6*p + 3*t*same
         + half*3*(h-1)*(t*cross - sum(
             u[i]**2*u[j] + v[i]**2*v[j] for i, j in ordered)))
    j0 = U + 3*su - 3*p - n*U + t*a - sum(
        u[i]*v[j]*v[k]*(v[j]+v[k]) for i, j, k in cyc)
    j1 = ((13-6*h)*V + 2*same + (8-3*h)*cross - 2*t**2
          + sum(u[i]**2*v[j] for i, j in ordered)
          + (10+3*h)*a - t*sv + 2*t*b - 2*p*V
          - 2*sum(u[i]*u[j]*(u[i]+u[j])*v[k] for i, j, k in cyc))
    z = t*su - sum(u[i]*(v[j]-v[k])**2 for i, j, k in cyc)
    y = -t - sv - b + n*t - sum(u[i]*u[j]*v[k]**2 for i, j, k in cyc)
    return n, r, j0, j1, z, y


def constants(A, B, C, D, E, F):
    k, H, R = B*C, B*F+C*E, E*F
    s, m, X, Y = B+C, E+F, B*B+C*C, E*E+F*F
    r = (9*h-27*h*h - 3*(A*A-A*D+D*D-B*E-C*F+2*R)
         - 3*half*(h-1)*(2*A*s + X - A*m-D*s-H+2*D*m+Y))
    j0 = 3+3*h-s*(A-2*D)-(1+3*h)*k+4*H+Y+R
    j1 = (3*h-45 + 4*A*s-2*D*s + (8-3*h)*H + 3*X
          + (10+3*h)*k + 3*D*m+2*Y+11*R)
    z = s*(A-2*D)-Y+2*R+k+2*H
    y = -3-R+2*k+H
    return k, r, j0, j1, z, y


def check_table():
    values = polynomials(u, v, t)
    for i, (poly, color) in enumerate(zip(values, (0, 0, 0, 1, 2, 2))):
        for e in S.Poly(poly, *u, *v, t).monoms():
            assert (sum(e[3:6])+2*e[6]) % 3 == color, i
        for perm in itertools.permutations(i3):
            subs = {arr[k]: arr[perm[k]] for k in i3 for arr in (u, v)}
            assert S.expand(poly.xreplace(subs) - poly) == 0, i
    test = polynomials((w**2+2*h+A/w, B/w, C/w),
                       (w**2+h-1+D/w, -1+E/w, -1+F/w), w**2)
    for i, (raw, claim) in enumerate(zip(test, constants(A, B, C, D, E, F))):
        assert S.Poly(S.expand(w**4*(raw-claim)), w).degree() <= 3, i
    k, _, j0, j1, z, _ = constants(A, B, C, D, E, F)
    H, R = B*F+C*E, E*F
    X, Y = B**2+C**2, E**2+F**2
    assert S.expand(j0+z - (3+3*h-3*h*k+6*H+3*R)) == 0
    rem = 3*h-45+3*X+6*Y+(6+3*h)*k-3*h*H+3*R
    assert S.expand(j1-4*z-rem-3*D*(2*(B+C)+E+F)) == 0


def check_exceptional_phase():
    a = S.Symbol("a")
    d = -(1+2*a*a)/(2+a)
    r = constants(2*d+a*a, 1, 0, d, a, 0)[1] - 9*h + 27*h*h
    assert S.cancel(-2*(a+2)**2*r/3 -
                    (a-1)**2*(a*a+a+1)*(2*a*a-(h+1)*a+8-2*h)) == 0
    assert S.expand((2*a*a-(h+1)*a+8-2*h).subs(a, -half)) == 9-3*half*h
    k, X, Y, H, R = S.symbols("k X Y H R")
    rem = 3*h-45+3*X+6*Y+(6+3*h)*k-3*h*H+3*R
    assert rem.subs({h: 6, k: 4, X: -8, Y: -2, H: -4, R: 1}) == 108
    assert rem.subs({h: -3, k: -half, X: -half, Y: 1, H: half, R: -7*half}) == -54


if __name__ == "__main__":
    check_table()
    check_exceptional_phase()
    print("Six polynomial identities, permutation symmetries, weights and phase exclusions passed.")
