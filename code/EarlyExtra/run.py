"""Certify upper bounds on a pair of consecutive layers."""
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys

FILE = Path(__file__).resolve().parents[2] / 'certificates/EarlyExtra/bounds.json'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def solve(n):
    # Build the table in order of increasing total size.
    f = [[0]*(n+1) for _ in range(n+1)]
    for size in range(2, 2*n+1):
        for p in range(max(1, size-n), min(size-1, n)+1):
            q = size-p
            f[p][q] = max(f[i][q-j]+f[p-i][j]+min(p-i,q-j)
                          for i in range(p) for j in range(q))
    return f


def verify(f,n):
    require(type(f) is list and len(f)==n+1, 'row count')
    for row in f:
        require(type(row) is list and len(row)==n+1, 'column count')
        require(all(type(d) is int and d>=0 for d in row), 'nonnegative integers only')
    for p,q in product(range(n+1), repeat=2):
        d = f[p][q]
        require(f[q][p]==d, 'symmetry')
        if p*q==0:
            require(d==0, 'boundary condition')
        elif p>=q:
            attained = False
            for a in range(1,p+1):
                for b in range(1,q+1):
                    v = f[a][q-b]+f[p-a][b]+(a if a<b else b)
                    if v>d:
                        raise ValueError('upper bound too small')
                    attained |= v==d
            require(attained, 'maximum too large')


def gram(rows):
    a,b,c = rows
    def dot(x,y):
        return sum(i*j for i,j in zip(x,y))
    x,y,z = (dot(r,r) for r in rows)
    u,v,w = dot(a,b),dot(b,c),dot(c,a)
    return x*y*z + 2*u*v*w - x*v*v - y*w*w - z*u*u


def signed_test():
    count = marks = flips = 0
    for data in product((0,1), repeat=12):
        rows = [list(data[i:i+4]) for i in (0,4,8)]
        common = [{c for c in range(4) if a[c] and b[c]} for a,b in combinations(rows,2)]
        if any(len(u)>1 for u in common):
            continue
        count += 1
        cycle = all(common) and len(set.union(*common))==3
        matchings = sum(all(rows[i][cols[i]] for i in range(3))
                        for cols in permutations(range(4),3))
        before = gram(rows)
        require(before==matchings+2*cycle, 'Gram identity')
        for r,c in product(range(3),range(4)):
            if rows[r][c]:
                rows[r][c] = -1
                delta = before-gram(rows)
                rows[r][c] = 1
                require(delta==4*(cycle and any(c in u for u in common)), 'sign identity')
                marks += 1
                flips += delta==4
    require((count,marks,flips)==(1952,9192,576), 'unexpected totals')
    print('admissible 3 by 4 boards %d, marks %d, nonzero changes %d' % (count,marks,flips))


def tests():
    small = solve(4)
    verify(small,4)
    for i,j,bad in [(0,0,1),(1,1,0),(1,1,2),(2,2,True),(2,2,-1),(3,4,0)]:
        sample = [row[:] for row in small]
        sample[i][j] = bad
        try:
            verify(sample,4)
        except ValueError:
            continue
        raise RuntimeError('invalid table accepted')
    signed_test()
    print('six corruptions rejected')


if __name__ == '__main__':
    if len(sys.argv)!=2 or sys.argv[1] not in ('test','verify','reproduce'):
        raise SystemExit('expected test, verify or reproduce')
    if sys.argv[1]=='test':
        tests()
    else:
        f = json.loads(FILE.read_text(encoding='utf-8'))
        verify(f,58)
        if sys.argv[1]=='reproduce':
            require(f==solve(58), 'second calculation differs')
            signed_test()
        require((f[7][7],f[58][58])==(18,255), 'numerical bounds differ')
        print('F(7,7) = 18, F(58,58) = 255')
