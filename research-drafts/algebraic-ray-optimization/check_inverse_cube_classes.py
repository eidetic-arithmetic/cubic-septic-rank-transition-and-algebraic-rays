"""Exact regression for inverse cube classes in Corollary 12.3."""
from itertools import product, combinations
from math import isqrt

def rank(columns):
    return len({tuple(k*a % 3 for a in row) for row in columns for k in (0,1,2)})

assert rank([(1,0),(2,0)]) == 3
assert rank([(1,0),(0,1)]) == 5
assert rank([(1,0),(0,1),(1,1)]) == 7
pairs = 0
for n in range(1,5):
    vectors = [x for x in product(range(3),repeat=n) if any(x)]
    for a,b in combinations(vectors,2):
        opposite = all((x+y)%3==0 for x,y in zip(a,b))
        assert rank([a,b]) == (3 if opposite else 5)
        pairs += 1

def norm(m,x,y,z):
    return x**3 + m*y**3 + m*m*z**3 - 3*m*x*y*z

x,y,z=1,0,0
count=0
for k in range(1,401):
    x,y,z=x+2*y+2*z,x+y+2*z,x+y+z
    assert norm(2,x,y,z)==1
    if k%4==0:
        assert (x%2,y%2,z%2)==(1,0,0)
        assert norm(4,x,z,y//2)==1
        scale=1+isqrt(x-1)
        for c,m in ((y,2),(z,4),(z,4),(y//2,16)):
            assert m*(scale*c-2)**3 < (scale*x)**3 < m*(scale*c+2)**3
        count+=1
print(f"{count} unit-orbit points and {pairs} column-pair rank tests; last x has {len(str(x))} digits")
