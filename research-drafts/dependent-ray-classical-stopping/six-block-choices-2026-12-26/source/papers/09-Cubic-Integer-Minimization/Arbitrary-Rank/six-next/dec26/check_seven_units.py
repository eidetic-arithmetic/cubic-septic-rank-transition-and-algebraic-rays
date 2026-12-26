"""Mixed-coordinate affine checks for seven-units.md. Only integer arithmetic."""
from itertools import combinations, product

prime, omega = 19, 7
marks = list(product((1, omega, pow(omega, 2, prime)), repeat=2))
leading = [[1,z,z*z,w,w*w,z*w,0] for z,w in marks]
offset = [[0,-5*z,-4*z*z,-w,-2*w*w,-3*z*w,-6] for z,w in marks]


def rank(rows):
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            a = row[j] % prime
            if a == 0:
                continue
            if j not in pivots:
                pivots[j] = [(x*pow(a, -1, prime)) % prime for x in row]
                break
            row = [x-a*y for x,y in zip(row,pivots[j])]
    return len(pivots)


def check():
    assert (1+omega+omega**2) % prime == 0
    for first, both in ((6,2),(4,3)):
        cases, lines = 0, 0
        for I in combinations(range(9),first):
            for J in combinations(I,both):
                cases += 1
                edge = any(len({marks[i][h] for i in I}) == 2 and
                           len({marks[i][h] for i in J}) == 1 for h in (0,1))
                lines += edge
                assert rank([leading[i] for i in I]+[offset[i] for i in J]) == 7-edge
        print(first,both,cases,lines)
    # The mixed column is the sixth (index 5).
    tri = [row for i in (0,1,3) for row in (leading[i],offset[i])]
    assert rank([row[:5]+row[6:] for row in tri]) == 6
    print('mixed pivot passed')


if __name__ == '__main__':
    check()
