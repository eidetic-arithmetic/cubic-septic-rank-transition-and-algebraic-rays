"""Exact checks for the affine norm obstruction and product content.

No numerical algebraic approximation is used.  These checks verify finite
identities; the manuscript proves the all-height statements.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm
from random import Random

ZERO=(Q(0),Q(0))
ONE=(Q(1),Q(0))
OMEGA=(Q(0),Q(1))

def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def sub(x,y): return add(x,neg(y))
def mul(x,y):
    a,b=x; c,d=y
    return (a*c-b*d,a*d+b*c-b*d)
def scale(x,r): return (x[0]*r,x[1]*r)
def summation(xs):
    ans=ZERO
    for x in xs: ans=add(ans,x)
    return ans
def conj(x): return (x[0]-x[1],-x[1])
def wpow(k): return (ONE,OMEGA,(-Q(1),-Q(1)))[k%3]
def chi(s,g): return wpow(s[0]*g[0]+s[1]*g[1])
def negidx(s): return ((-s[0])%3,(-s[1])%3)
def diff(i,j): return ((i[0]-j[0])%3,(i[1]-j[1])%3)
G=list(product(range(3),repeat=2))
S=[(0,0),(1,0),(2,0),(0,1),(0,2),(1,1),(2,2)]
MU=dict(zip(S,[0,2,1,2,1,-2,-1]))

def check_linear_obstruction():
    missing=[(1,2),(2,1)]
    allowed=0
    max_matches=0
    for i,j in product(G,repeat=2):
        if i==j: continue
        a,b=missing
        determinant=sub(mul(chi(negidx(a),i),chi(negidx(b),j)),
                        mul(chi(negidx(a),j),chi(negidx(b),i)))
        diagonal=(diff(i,j)[0]==diff(i,j)[1])
        assert (determinant==ZERO)==diagonal
        if not diagonal: continue
        allowed+=1
        coeff={s:scale(sub(chi(negidx(s),i),chi(negidx(s),j)),Q(1,9))
               for s in S}
        offsets={}
        for g in G:
            slope=summation(mul(coeff[s],chi(s,g)) for s in S)
            assert slope==(ONE if g==i else neg(ONE) if g==j else ZERO)
            if slope==ZERO:
                center=mul(chi((1,1),g),summation(
                    scale(mul(coeff[s],chi(s,g)),MU[s]) for s in S))
                offsets[g]=center
        counts=sorted(Counter(offsets.values()).values())
        assert counts==[1,2,2,2]
        max_matches=max(max_matches,max(counts))
    assert allowed==18 and max_matches==2

    i,j=(0,0),(1,1)
    coeff={s:scale(sub(chi(negidx(s),i),chi(negidx(s),j)),Q(1,9))
           for s in S}
    h=(Q(2,3),Q(1,3))
    expected=[h,ZERO,wpow(2),ZERO,h,neg(ONE),wpow(2),neg(ONE),h]
    rows=[]
    for g,e in zip(G,expected):
        center=mul(chi((1,1),g),summation(
            scale(mul(coeff[s],chi(s,g)),MU[s]) for s in S))
        assert center==e
        slope=summation(mul(coeff[s],chi(s,g)) for s in S)
        rows.append((g,slope,center))
    print("18 admissible ordered two-point supports; each has offset multiplicities 2,2,2,1.")
    print("Canonical exact table (g, slope, constant coefficient, omega coefficient):")
    for g,slope,c in rows:
        print(g,slope,c[0],c[1])

def check_product_anchors():
    mu=dict(MU);mu[(1,2)]=mu[(2,1)]=3
    groups=Counter()
    vals={}
    for g in G:
        c=scale(summation(scale(chi(negidx(s),g),mu[s]) for s in G),Q(1,9))
        pull=mul(chi((2,2),g),c)
        vals[g]=pull
        if g==(0,0):
            assert pull==ONE
        elif pull==ZERO: groups["T"]+=1
        elif pull==neg(ONE): groups["T+kappa"]+=1
        else:
            assert mul(pull,pull)==(-Q(1,3),Q(0))
            groups["T^2+kappa^2/3"]+=1
    assert groups=={"T":4,"T+kappa":2,"T^2+kappa^2/3":2}
    assert vals[(1,1)]==conj(vals[(2,2)])
    assert max(Q(groups["T"],1),Q(groups["T+kappa"],1),
               Q(groups["T^2+kappa^2/3"],2))==4
    print("Recovered-product anchor groups 4/1, 2/1, 2/2; exact optimum R_aff = 4.")

def weak_compositions(k,n):
    if n==1:
        yield (k,)
    else:
        for j in range(k+1):
            for rest in weak_compositions(k-j,n-1):
                yield (j,)+rest

def check_product_content():
    rng=Random(6056383)
    count=0
    for n in range(2,6):
        for k in range(1,6):
            for _ in range(40):
                w=[rng.randrange(1,80)]+[rng.randrange(-20,21) for _ in range(n-1)]
                q=w[0];g=gcd(*w);den=q**(k-1)
                vals=[]
                for exps in weak_compositions(k,n):
                    v=1
                    for x,a in zip(w,exps):v*=x**a
                    vals.append(v)
                lcd=lcm(*(Q(v,den).denominator for v in vals))
                assert gcd(*vals)==g**k
                assert lcd==den//gcd(den,g**k)
                count+=1
    print(f"{count} exact full-product gcd/LCD comparisons.")

if __name__=="__main__":
    check_linear_obstruction()
    check_product_anchors()
    check_product_content()

