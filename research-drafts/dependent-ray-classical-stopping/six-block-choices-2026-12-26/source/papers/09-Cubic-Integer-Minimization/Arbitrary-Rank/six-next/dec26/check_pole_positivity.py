"""Exact residue, positivity and rank calculations for ternary labels."""

from itertools import combinations, product
from sympy import I, Matrix, Rational, diag, eye, zeros


def negative(i):
    return tuple(-x % 3 for x in i)


def phase(g, i):
    return sum(x*y for x, y in zip(g, i)) % 3


all_marks = list(product(range(3), repeat=2))
zero = all_marks[0]
upper = [i for i in all_marks if i < negative(i)]
marks = upper + list(map(negative, upper))
weights = dict(zip(upper, (2, 3, 5, 7)))


def cubic(i, j, k):
    return sum(w for g, w in weights.items()
               if len({phase(g, i), phase(g, j), phase(g, k)}) == 3)


def matrix(power):
    return Matrix(len(marks), len(marks), lambda i, j:
                  0 if i == j else
                  Rational(cubic(zero, marks[i], marks[j]))/(z[i]-z[j])**power).applyfunc(lambda x: x.expand())


def check_positive(A):
    m = len(upper)
    B = (I*A[:m, m:]).applyfunc(lambda x: x.expand(complex=True))
    assert B == B.H
    assert all(B[:k, :k].det().expand() > 0 for k in range(1, m+1))
    for k in range(1, m+1):
        for choice in combinations(range(m), k):
            both = list(choice)+[i+m for i in choice]
            assert A.extract(both, both).det(method="domain-ge") != 0


if __name__ == "__main__":
    z = [-2+I, 1+I, 2*I, 3+2*I]
    z += [t.conjugate() for t in z]
    C, M, H, K = [matrix(j) for j in range(4)]
    B = -(M.inv(method="DM")*H).applyfunc(lambda x: x.expand())
    R = (-H*B-2*K).applyfunc(lambda x: x.expand())
    assert (M.T+M).is_zero_matrix and (R.T+R).is_zero_matrix
    check_positive(M)
    check_positive(R)
    a = Matrix([1, I, 2-I, 3+2*I, 1, -I, 2+I, 3-2*I])
    b = B*a
    assert (M*b+H*a).applyfunc(lambda x: x.expand()) == zeros(len(marks), 1)
    for t in (0, 1, 2, Rational(-1, 2)):
        Z = diag(*(1/(t-u) for u in z))
        Y = Z*(Z*a+b)
        value = ((Y.T*C*Y)[0]/2).expand()
        assert value > 0 and value == (a.T*Z*R*a)[0].expand()
    # Form the remaining equations using the original differences.
    rows = []
    for i, j in combinations(range(len(marks)), 2):
        linear = zeros(1, len(marks))
        for k in range(len(marks)):
            c = cubic(marks[i], marks[j], marks[k])
            if c:
                x, y = Rational(1)/(z[i]-z[k]), Rational(1)/(z[j]-z[k])
                linear += c*((y*y-x*x)*eye(len(marks))[k, :]+(y-x)*B[k, :])
        row = [x/(z[i]-z[j]) for x in linear]
        rows.append(row+[C[i,j], C[i,j]*(z[i]+z[j])])
    rank = Matrix(rows).applyfunc(lambda x: x.expand()).to_DM().rank()
    assert rank == len(marks)+2
    print("Both Hermitian tests and all principal minors pass.")
    print("All four rational evaluations match the residues. Final rank", rank)
