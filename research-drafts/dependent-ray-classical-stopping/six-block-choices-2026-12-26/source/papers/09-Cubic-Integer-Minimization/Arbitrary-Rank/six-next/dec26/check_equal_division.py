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


def corrected_products():
    # Test the full expansion with rational errors. Constant, row and column
    # terms are removed exactly. Test C common but nonzero outside K.
    rng=Random(654213)
    s,t,k=8,31,10
    def centered(t):
        a=[rng.randint(-20,20) for _ in range(t-1)]
        return a+[-sum(a)]
    def rows():
        return S.Matrix([centered(t) for _ in range(s)])
    P,V=rows(),rows()
    common=S.Matrix([centered(t)]*s)
    C=common+S.Matrix([centered(k)+[0]*(t-k) for _ in range(s)])
    Cp=C[:,:k].row_join(S.zeros(s,t-k))
    A,B=-C-(2*P+V)/9,-C-(P+2*V)/9
    assert 2*A-B==-C-P/3 and 2*B-A==-C-V/3
    D=S.Matrix(s-1,s,lambda i,j: int(i+1==j)-int(j==0))
    alt=lambda X: D*(X-X.T)*D.T
    X=10**12*S.ones(s,t)
    e,f=(S.Matrix(s,t,lambda i,j:rng.randint(-11,11))/10**6 for _ in range(2))
    y,z=X+A+e,X+B+f
    result=alt(y*z.T+(y-X)*Cp.T+Cp*(z-X).T)
    exact=alt(P*V.T)/27+alt(e*(B+C).T+(A+C)*f.T+e*f.T)
    assert result==exact
    pairs=[(i,j) for i in range(s) for j in range(s) if i!=j]
    coords=list(combinations(range(s-1),2))
    block=S.Matrix([[D[i,h]*D[j,l]-D[i,l]*D[j,h] for h,l in pairs]
                     for i,j in coords])
    rc=S.Matrix([[int(i==l) for l in range(s)]+[int(j==l) for l in range(s)]
                  for i,j in pairs])
    assert block*rc==S.zeros(len(coords),2*s)
    assert block.rank()==21 and rc.rank()==15
    assert -Q(block.rank(),2)+Q(rc.rank()-1,2)+3==-Q(1,2)
    print('Corrected products with errors, 21 independent forms and cost passed.')


def coupled_rows():
    n=900
    m=n-1
    rng=Random(713)
    for i in (0,2,4):
        # Assign generic rational scales, solve consecutive ratio equations
        # exactly on the forest, and verify the resulting two-row identities.
        xi={j:(rng.randrange(1,20),rng.randrange(1,20)) for j in range(6,m)}
        w={}
        for j,(a,b) in xi.items():
            k=(i+j)%m
            w.setdefault(k,Q(1))
            assert (k+1)%m not in w
            w[(k+1)%m]=w[k]*a/b
        assert all(a*w[(i+j)%m]==b*w[(i+j+1)%m] for j,(a,b) in xi.items())
    print('Three disjoint contrast recurrences passed on',3*(m-6),'edges.')


def rank_witnesses():
    # Check the actual translation entries in the two equation matrices
    # on disjoint color lists, in a prime field. A successful modular
    # determinant witnesses a rational nonvanishing for this finite test.
    p=1000003
    n=16384
    S0=[1<<i for i in range(8)]
    assert len({i+j for i,j in combinations(S0,2)})==28
    k=3
    width=len(S0)*(len(S0)+k)
    qs=list(range(257,257+128*width,128))
    assert max(qs)<n-131
    assert len({i+q for i in S0 for q in qs})==8*width
    rng=Random(8181)
    scales={}
    def xi(i,j):
        return scales.setdefault((i,j),rng.randrange(1,p))
    def rank(A):
        A=[list(row) for row in A]
        for j in range(len(A)):
            i=next(i for i in range(j,len(A)) if A[i][j]%p)
            A[j],A[i]=A[i],A[j]
            v=pow(A[j][j],-1,p)
            for i in range(j+1,len(A)):
                z=A[i][j]*v%p
                A[i]=[(x-z*y)%p for x,y in zip(A[i],A[j])]
        return len(A)
    for rev in (False,True):
        L=(lambda i,j:xi(j,i)) if rev else xi
        M=[]
        for q in qs:
            row=[]
            for i in S0:
                for h in S0:
                    r=q+i-h
                    assert r>128
                    # Unit norms, omit common -1/9, use arbitrary nonzero
                    # row weights in place of primes for this rank test.
                    ratio=(h+1)*pow(r+1,-1,p)%p
                    if rev:
                        ratio=pow(ratio,-1,p)
                    row.append(L(i,q)*L(r,h)**2*pow(L(h,r),-1,p)*ratio%p)
                row.extend(L(i,q)*rng.randrange(p)%p for _ in range(k))
            M.append(row)
        assert rank(M)==width
    print('Two',width,'by',width,'translation and auxiliary minors passed.')


def marked_budgets():
    from math import isqrt
    for n in range(900,100001,2):
        b=6*(isqrt(n)//4)
        assert b*b//4+b<=n and (n-b-1)//2>=b
        h=isqrt(n-1)+1
        assert h*h-n+h>=h
    # Two basis groups give all quadratic coefficients by polarization.
    rng=Random(27)
    for r in (1,4,9):
        A,B=(S.Matrix(r,r,lambda i,j:rng.randrange(1,99)) for _ in range(2))
        assert A.det()*B.det()!=0
        cols=[]
        for i in range(r):
            for j in range(i,r):
                P=S.zeros(r,r)
                P[i,j]=P[j,i]=1
                cols.append((A*P*B.T).reshape(r*r,1))
        assert S.Matrix.hstack(*cols).to_DM().convert_to(S.GF(1000003)).rank()==r*(r+1)//2
    print('Marked budgets and two-group polarization ranks passed.')


if __name__=='__main__':
    corrected_products()
    coupled_rows()
    rank_witnesses()
    marked_budgets()
