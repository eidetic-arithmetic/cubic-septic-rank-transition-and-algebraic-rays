"""Exact checks for Shared-Products.tex. Run with python3 -B and SymPy."""
from collections import defaultdict
from itertools import combinations, product
from fractions import Fraction as Q

import sympy as s


def add(*args):
    return tuple(sum(z) % 3 for z in zip(*args))


def neg(x):
    return tuple(-a % 3 for a in x)


def basis(n):
    return [tuple(int(i == j) for i in range(n)) for j in range(n)]


def signed(C):
    return set(C) | set(map(neg, C))


def representations(C):
    out = defaultdict(list)
    for a, b in combinations(C, 2):
        for x, y in product((a, neg(a)), (b, neg(b))):
            out[add(x, y)].append((x, y))
    assert not (set(out) & (signed(C) | {tuple(0 for _ in C[0])}))
    return out


def algebra():
    A, B, C, x, y, z, a, b = s.symbols('A B C x y z a b')
    T, U, V = (x+y)/(A-B), (x+z)/(A-C), (y+z)/(B-C)
    J, K = (a*a-T*T)/4-A-B, (a*a-U*U)/4-A-C
    expr = x+T*(J-A)+x+U*(K-A)-(T+V-U)*(J-K)
    num, den = s.fraction(s.cancel(expr))
    # Reduce by the three monic curve equations, with no specialization.
    for D, F in ((A,x), (B,y), (C,z)):
        assert not den.has(F)
        num = s.rem(num, F**2+4*D**3-(a*D+b)**2, F)
    assert s.expand(num) == 0
    def edge(i, j):
        return i*i*j/(j**3-i**3)
    triples = [(x,y,z),(y,z,x),(z,x,y)]
    assert s.cancel(sum(edge(i,j)*edge(i,k) for i,j,k in triples)) == 0
    assert s.cancel(sum(edge(j,i)*edge(k,i) for i,j,k in triples)) == 0
    assert s.cancel(edge(x,y)**3+edge(y,x)**3-edge(x,y)*edge(y,x)) == 0
    print("Cubic remainder and both clique equations passed.")


def overlap(opposite=False):
    edges = [(0,1,1),(0,2,-1),(1,2,1),(0,3,1),(2,3,-1)]
    if opposite:
        edges.append((0,1,-1))
    B = basis(4 + 3*len(edges))
    C = B[:4]
    groups = []
    for t,(i,j,sign) in enumerate(edges):
        a, b = B[i], B[j] if sign > 0 else neg(B[j])
        h = add(a,b)
        es = [add(a,h)]
        for p in B[4+3*t:7+3*t]:
            C.extend([p, add(h,neg(p))])
            es.append(add(p,h))
        groups.append((h,es))
    reps = representations(C)
    actual = {d:len(v) for d,v in reps.items() if len(v)>1}
    expect = {}
    for h, es in groups:
        for z in signed([h]):
            expect[z] = len(es)
        for a,b in combinations(es,2):
            for d,e in product(signed([a]),signed([b])):
                expect[add(d,e)] = 2
    assert actual == expect
    for h,es in groups:
        diffs = {add(d,e) for a,b in combinations(es,2)
                 for d,e in product(signed([a]),signed([b]))}
        tests = set(diffs) | signed(es[1:])
        for tri in combinations(es,3):
            tests.update(add(*v) for v in product(*(signed([a]) for a in tri)))
        assert not tests & signed(C)
        external = set(actual)-diffs-signed([h])
        for t in tests:
            for g in diffs:
                z = add(t,neg(g))
                if z not in external:
                    continue
                assert opposite and z in signed(es[:1])
                # Opposite center. Check its two mixed endpoint coefficients.
                pivot = {add(e,neg(h)) for e in signed(es[:1])}
                def slots(pair):
                    return {a if a in pivot else neg(a): 1 if a in pivot else -1
                            for a in pair if a in pivot or neg(a) in pivot}
                Z = [slots(pair) for pair in reps[z] if slots(pair)]
                assert len(Z)==1 and set(Z[0])==pivot
                total = 0
                for sign,pair in zip((1,-1),reps[g]):
                    for a,sig in slots(pair).items():
                        total += sign*(1+(sig==Z[0][a]))
                assert total == 0
    print("Overlaps:",len(C),"blocks,",len(actual),"signed collisions.")


def cartesian(n,m):
    B = basis(n+m)
    cells = {(i,j):add(B[i],B[n+j]) for i in range(n) for j in range(m)}
    C = list(cells.values())
    S = signed(C) | {(0,)*(n+m)}
    SS = {add(a,b) for a in S for b in S}
    rows = defaultdict(set)
    for pairs in representations(C).values():
        if len(pairs)<2:
            continue
        for x,y in pairs:
            rows[add(y,neg(x))].add(x)
            rows[add(x,neg(y))].add(y)
    assert max(map(len,rows.values())) <= 2
    assert set().union(*rows.values())==signed(C)
    count = 0
    for size in (4,3):
        rivals = defaultdict(list)
        for g in rows:
            for v in S:
                rivals[add(g,v)].append((g,v))
        delete = []
        for h in rows:
            if sum(bool(a) for a in h)!=size:
                continue
            negated = size==3 and h.count(1)>h.count(2)
            J = {neg(a) if negated else a for (i,j),a in cells.items()
                 if not h[i] and not h[n+j]}
            assert 2*len(J)>=n*m-1
            for v in J:
                k = add(h,v)
                assert k not in SS
                assert [(g,w) for g,w in rivals[k] if w in J]==[(h,v)]
                assert all(not rows[g] & J for g,w in rivals[k])
                count += 1
            delete.append(h)
        for h in delete:
            del rows[h]
    assert not rows
    print("Cartesian:",n*m,"cells,",count,"translated degree tests.")


def small_sides():
    # Signed row supports after taking the affine grade.
    for n in range(3,9):
        E=basis(n)
        nr=set(map(neg,E)) | {add(i,j) for i,j in combinations(E,2)}
        pr=set(map(neg,nr))
        meet=set.intersection(*[{add(h,i) for h in nr} for i in E])
        zero=(0,)*n
        assert meet==({zero,add(*E)} if n==3 else {zero})
        for v in meet-{zero}:
            assert not {add(v,i) for i in E} & pr
        for i,j in combinations(E,2):
            h=neg(add(i,j))
            for u in set(E)-{i,j}:
                assert [(g,w) for g in pr for w in E if add(g,w)==add(h,u)]==[(h,u)]
    print("Affine grade, three-row intersection and signed row tests passed.")


def construct(n):
    # Entire core drift with real radicals represented by rational coefficients
    # times ternary monomials. Use g_ij = z_j/z_i, z_i^3 = t_i.
    t = [2,3,5,7,11,13,17,19,23,29][:n]
    n = len(t)
    E = basis(n)
    zero = (0,)*n
    def mul(x,y):
        a,d=x
        b,e=y
        v=a*b
        for i in range(n):
            if d[i]+e[i]>=3:
                v *= t[i]
        return v,add(d,e)
    P=[[] for _ in E]
    T=[[] for _ in E]
    edge={}
    for i,j in product(range(n),repeat=2):
        if i==j:
            continue
        h=add(neg(E[i]),E[j])
        v=(Q(1,t[j]-t[i]),h)
        P[i].append(v)
        T[j].append(v)
        edge[i,j]=v
    drift=defaultdict(Q)
    def quadratic(p,q,w):
        for a,b in product(p,q):
            v,h=mul(a,b)
            drift[h]+=w*v
    def block(p,q,w):
        quadratic(p,p,w)
        quadratic(q,q,w)
        quadratic(p,q,w)
    for i in range(n):
        block(P[i],T[i],1)
    allowed={h for v,h in edge.values()}
    assert {h for h,v in drift.items() if v} <= allowed|{zero}
    for i,j in combinations(range(n),2):
        x,h=edge[i,j]
        y,k=edge[j,i]
        for a,b in [(1,0),(0,1),(-1-x,-1-y)]:
            block([(a,h)],[(b,k)],2)
        for z in [h,k]:
            translation=-drift[z]
            drift[z]+=translation
    assert all(not v for h,v in drift.items() if h!=zero)
    print("Core clique with",n,"vertices passed exact drift tests.")


if __name__=="__main__":
    algebra()
    overlap()
    overlap(True)
    cartesian(7,7)
    cartesian(8,9)
    small_sides()
    construct(10)
