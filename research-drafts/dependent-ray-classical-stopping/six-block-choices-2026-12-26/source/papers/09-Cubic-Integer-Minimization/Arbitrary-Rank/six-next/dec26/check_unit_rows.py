"""The nine affine incidences from unit-rows.md, in F_7 with omega = 2."""
from itertools import combinations, product

marks = list(product((1, 2, 4), repeat=2))
leading = [[1,x,x*x,y,y*y,x*y,0] for x,y in marks]
offset = [[0,-5*x,-4*x*x,-y,-2*y*y,-3*x*y,-6] for x,y in marks]


def rank(rows):
    pivots = {}
    for row in rows:
        for j in range(7):
            a = row[j] % 7
            if a == 0:
                continue
            if j not in pivots:
                pivots[j] = [(x*pow(a, -1, 7)) % 7 for x in row]
                break
            row = [x-a*y for x,y in zip(row,pivots[j])]
    return len(pivots)


def check():
    assert pow(2,3,7) == 1 and (1+2+4) % 7 == 0
    large = list(combinations(range(9),7))
    small = list(combinations(range(9),4))
    assert all(rank([leading[i] for i in I]) == 6 for I in large)
    assert all(rank([row for i in I for row in (leading[i],offset[i])]) == 7 for I in small)
    example = [1,1,1,0,0,0,-(5*2+4*4)*pow(6,-1,7)]
    def nonzero(row):
        return sum(x*y for x,y in zip(example,row)) % 7 != 0
    p = sum(nonzero(row) for row in leading)
    d = sum(not nonzero(a) and nonzero(b) for a,b in zip(leading,offset))
    assert (p,d,9-p-d) == (3,3,3)
    print(f'{len(large)} leading and {len(small)} joint rank checks passed, equality (3,3,3)')


if __name__ == '__main__':
    check()
