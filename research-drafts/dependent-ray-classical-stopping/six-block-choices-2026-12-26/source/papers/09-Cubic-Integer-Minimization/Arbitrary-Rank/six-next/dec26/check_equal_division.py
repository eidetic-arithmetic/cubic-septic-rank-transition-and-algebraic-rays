"""Finite exact checks for Equal-Division.tex. Run python3 -B check_equal_division.py."""
from itertools import combinations, product
from random import Random
from fractions import Fraction as Q
import sympy as S


def arrays(n=900, s=16):
    # The rational test values are formal normalized row factors. This test
    # checks the correlations without assuming independence of cube classes.
    m=n-1
    I=range(s)
    E=[Q(2+i%11,3+i%7) for i in range(n)]
    pi=[x**-3 for x in E]
    a=[1+i%4 for i in I]
    d=[2+i%3 for i in I]
    b=[1+i%5 for i in range(n)]
    h=[2+i%13 for i in range(n)]
    banned={(i+j)%m for i,j in combinations(I,2)} | {2*i%m for i in I} | {67,78,101}
    keep=[t for t in range(m) if t not in banned]
    nplus,nminus=Q(7),Q(11)
    def entries(i,t):
        j=(t-i)%m
        assert j>=s
        x=a[i]*b[j]
        y=d[i]*h[j]
        return (-nminus*y*y*pi[i]/(9*x*pi[j]),-nplus*x*x*pi[j]/(9*y*pi[i]),
                x*E[i]/E[j],y*E[j]/E[i])
    table=[[entries(i,t) for t in keep] for i in I]
    R=[Q(h[i]**2,b[i]*pi[i]) if i>=s else 0 for i in range(m)]
    P=[b[i]/E[i] if i>=s else 0 for i in range(m)]
    V=[Q(b[i]**2*pi[i],h[i]) if i>=s else 0 for i in range(m)]
    W=[h[i]*E[i] if i>=s else 0 for i in range(m)]
    for i,j in product(I,repeat=2):
        cp=sum(x[0]*y[2] for x,y in zip(table[i],table[j]))
        cv=sum(x[1]*y[3] for x,y in zip(table[i],table[j]))
        for actual,L,Y,factor in (
          (cp,R,P,-nminus*d[i]**2*pi[i]*a[j]*E[j]/(9*a[i])),
          (cv,V,W,-nplus*a[i]**2*d[j]/(9*d[i]*pi[i]*E[j]))):
            val=sum(L[l]*Y[(l+i-j)%m] for l in range(m))
            exc=sum(L[(t-i)%m]*Y[(t-j)%m] for t in banned)
            assert actual==factor*(val-exc)
    assert 105-60==45 and 17-Q(45,2)==-Q(11,2)
    l=next(k for k in range(s,m) if all((k+i)%m not in banned for i in I))
    M=S.Matrix(s,s,lambda i,j: int((l+j-i)%m==l))
    assert M.rank()==s
    print('512 cyclic sums, translation minor and exponent passed at N =',n)


def monomials():
    # Use a single common color. i is matched with q, j with k.
    # a,b are the actual readings at i in the two opposite directions.
    # At j the forward column can be outgoing or incoming.
    a,b,c,e,t,u=S.symbols("a b c e t u")
    def pair(x,y):
        C=-y*y*u/(9*x*t)
        D=-x*x*t/(9*y*u)
        A=S.Matrix([-C-2*x/9,-D-y/9])
        B=S.Matrix([-C-x/9,-D-2*y/9])
        return A,B
    A,B=pair(a,b)
    dot=lambda v,w: t*v[0]*w[0]+u*v[1]*w[1]
    def coeff(expr,powers):
        return sum(term/S.prod(z**v for z,v in powers.items())
                   for term in S.expand(expr).as_ordered_terms()
                   if all(term.as_powers_dict().get(z,0)==v for z,v in powers.items()))
    assert S.cancel(coeff(dot(A,B),{a:0,b:2})+u/81)==0
    for F,G in (pair(c,e),pair(c,e)[::-1]):
        powers={a:1,b:0,c:-1,e:2}
        assert S.cancel(coeff(dot(A,G),powers)+2*u/81)==0
        assert S.cancel(coeff(dot(F,B),powers)+u/81)==0
    print('Both orientation choices and diagonal Laurent coefficient passed.')


def packing(n,s,d):
    # Round-robin matching with infinity at the last vertex.
    m=n-1
    rng=Random(82)
    def color(i,j):
        return (2*min(i,j) if max(i,j)==m else i+j)%m
    def partner(i,t):
        if i==m:
            return (t*((m+1)//2))%m
        return m if (t-i)%m==i else (t-i)%m
    assert n>=8*d*s**4+8*s**2
    for I in (set(range(s)),set(range(s-1))|{m},set(rng.sample(range(n),s))):
        marks=set(rng.sample(list(set(range(n))-I),n//2))
        internal={color(i,j) for i,j in combinations(I,2)}
        C={q:{color(i,q) for i in I} for q in set(range(n))-I-marks}
        C={q:c for q,c in C.items() if c.isdisjoint(internal)}
        B={q:{partner(i,t) for i in I for t in cs} for q,cs in C.items()}
        forbidden=set()
        for _ in range(d):
            pool=[q for q in B if B[q].isdisjoint(forbidden)]
            assert len(pool)>=s**4
            basis=[]
            colors=set()
            for q in pool:
                if C[q].isdisjoint(colors):
                    basis.append(q)
                    colors.update(C[q])
                if len(basis)==s*s:
                    break
            assert len(basis)==s*s
            w=rng.choice(basis)
            assert w in B[w] and B[w].isdisjoint(I)
            forbidden.update(B[w])
    print('Disjoint partner sets and spanning alternatives passed:',n,s,d)


if __name__=='__main__':
    monomials()
    arrays()
    for s,d in ((2,8),(3,5),(4,3)):
        packing(8*d*s**4+8*s**2,s,d)
