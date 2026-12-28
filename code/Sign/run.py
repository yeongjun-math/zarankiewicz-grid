"""Finite checks for square complexes of biplanes with block size 18."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
import json
from math import comb, factorial, lcm
from pathlib import Path
import sys

CERT = Path(__file__).resolve().parents[2] / 'certificates/Sign/weights.json'


def require(condition, context):
    if not condition:
        raise ValueError(context)


def read_cert():
    def unique_keys(pairs):
        d = dict(pairs)
        require(len(d) == len(pairs), 'duplicate key')
        return d
    return json.loads(CERT.read_text(encoding='utf8'), object_pairs_hook=unique_keys)


def degree_lists(edges):
    """Generate candidate degree lists on nine vertices by inserting edges."""
    states = {(0,) * 9}
    for _ in range(edges):
        states = {tuple(sorted([x + (i == j) + (i == k) for i, x in enumerate(s)],
                               reverse=True))
                  for s in states for j in range(9) for k in range(j)}
    for seq in sorted(states):
        if all(sum(seq[:r]) <= r*(r-1)+sum(min(x, r) for x in seq[r:])
               for r in range(1, 10)):
            yield tuple(filter(bool, seq))


@lru_cache(None)
def possibilities(w, opposite):
    """Necessary count tuples at a degree-one position of a balanced column."""
    require(max(opposite, default=0) <= 3, 'opposite arm too large')
    # Each available point takes no type, or c_j,e_j with j <= degree.
    hist = {(0,) * 6}
    for degree in opposite:
        hist |= {x[:i] + (x[i]+1,) + x[i+1:] for x in hist
                 for i in range(2*degree)}
    out = set()
    for counts in hist:
        c, e = counts[::2], counts[1::2]
        for b in range(2, 10):
            t = 10 - b - sum(c)
            if t <= 0 or sum(e) > b:
                continue
            if any(t*j > 8 and c[j-1] or t*j > 11 and e[j-1]
                   for j in (1, 2, 3)):
                continue
            for s in range(1 + (b - sum(e) if w == 6 else 0)):
                deg = [1]*s
                for j in range(3):
                    deg += [j+1]*c[j] + [j+2]*e[j]
                if sum(deg) % 2 or max(deg, default=-1) >= len(deg):
                    continue
                p = max(0, c[0] - sum(deg)//2)
                outside = 71+w-b*(17-b) + (10-t-s-sum(c)-sum(e))*(w+1)
                outside += (t+s)*(w-1)
                for j in range(1, 4):
                    outside += (c[j-1]+e[j-1])*(w-1+j*(j-1))
                outside -= 2*(w-1)*(p+t//2)
                floor = 71+w
                if w == 6 and t % 2:
                    floor += sum(c)-2*p+int(b % 2 == 0)
                if outside >= floor:
                    out.add((b,t,c,e,s))
    return out


def balanced_profiles():
    lists = [list(degree_lists(i)) for i in range(7)]
    require([len(x) for x in lists[:4]] == [1,1,2,5], 'small graphs')
    local = [len(possibilities(6, a)) for row in lists[:4] for a in row]
    require(local == [0,0,0,0,1,8,9,1,5], local)
    for a in lists[3]:
        if 1 in a:
            for _,_,c,e,_ in possibilities(6,a):
                require(2*(sum(c)+sum(e)-len(a)+a.count(1)) > a.count(1),
                        'pair coverage')
    require(possibilities(6,(2,)*3) == {(3,4,(0,3,0),(0,0,0),0)},
            'triangle signature')
    for i in [3,4,5]:
        require(max(row[0] for row in possibilities(6,(2,)*i)) <= 5, i)
    for w in range(1,6):
        for i in range(w):
            for a in lists[i]:
                if 1 in a and i > w//2:
                    continue
                for _,t,c,e,_ in possibilities(w,a):
                    require(w == 5 and a == (2,)*4 and t >= 3 and c[1] >= 2, (w,a,c,e))
    profiles = []
    for i in range(4):
        for a in lists[i]:
            for b in lists[6-i]:
                if i == 3 and a != (2,)*3 or i < 3 and 1 in b:
                    continue
                require((9-len(a))*(9-len(b)) >= 18, (a,b))
                profiles.append((a,b))
    require(len(profiles) == 13, profiles)
    print('Balanced local tuples', local, 'profiles', len(profiles))
    return profiles


def slots(profile):
    a,b = profile
    constrained = a == (2,)*3 and 1 in b
    for side,other in ((a,b),(b,a)):
        for m in side+(0,)*(9-len(side)):
            if constrained and m == 1:
                yield m,(4,)
            elif m == 0:
                yield m,tuple(t for t in range(10-len(other),11) if t != 9)
            else:
                top = 10-b.count(1) if constrained and side == a else 10+m
                yield m,tuple(range(1,top+1))


Z = lcm(*range(1,15))


@lru_cache(None)
def all_costs(profile, weights):
    # Min-plus convolution over the 18 positions.
    best = [0]
    for m, allowed in slots(profile):
        new = [None]*(len(best)+max(allowed))
        for t in allowed:
            value = weights[m]*(Z//t)
            for pos, old in enumerate(best):
                if old is not None and (new[pos+t] is None or old+value < new[pos+t]):
                    new[pos+t] = old+value
        best = new
    return best


def valid_cost(row, threshold):
    require(isinstance(row,list) and len(row) == 5 and
            all(type(v) is int for v in row), 'invalid coefficients')
    a,b,c,e,h = row
    require(e <= 0 and h <= 0, 'invalid signs')
    vals = {m: a+b*m+c*m*m+e*(m%2)+h*(10+m >= threshold) for m in range(-10,9)}
    require(min(vals.values()) >= 0, 'negative cost')
    return tuple(vals[m] for m in range(5))


def verify_costs(doc, profiles):
    cases = {'b5':(14,5,48,88), 'b4':(15,4,48,32), 'b3':(16,3,48,42),
             'b2':(17,3,48,56), 'plain':(19,0,48,88), 'odd':(19,0,56,88)}
    require(type(doc) is dict and set(doc) == set(cases), 'wrong cost keys')
    total = 0
    for name,(r,k,o,last) in cases.items():
        candidates = profiles
        if name in ('plain','odd'):
            candidates = [(a,b) for a,b in profiles
                          if not (1 in b or 1 in a and max(b) <= 2)]
            if name == 'plain':
                candidates = [(a,b) for a,b in candidates if max(a+b) == 2]
        require(isinstance(doc[name],list) and doc[name], name)
        uncovered = set(range(19,last+1))
        for row in doc[name]:
            low = valid_cost(row,r)
            upper = Z * sum(x*y for x,y in zip(row,(154,44,616,o,k)))
            tables = [all_costs(pair,low) for pair in candidates]
            for u in sorted(uncovered):
                key = 16+2*u
                if all(key >= len(table) or table[key] is None or
                       u*table[key] > upper for table in tables):
                    uncovered.remove(u)
        require(not uncovered,(name,uncovered))
        total += last-18
    require(total == 286,total)
    print('Cost certificates',sum(map(len,doc.values())),'parameters',total)


def split_parts(n, prev=3):
    if n == 0:
        yield ()
    for i in range(prev,n+1):
        for rest in split_parts(n-i,i):
            yield (i,)+rest


def cuts(sequence, sizes=()):
    # Equal sums still represent distinct blocks.
    if not sequence:
        if len(sizes) >= 2:
            yield ((324-sum(x*x for x in sizes))//2,
                   (-1)**len(sizes)*factorial(len(sizes)-2))
        return
    x = sequence[0]
    for k in range(len(sizes)):
        yield from cuts(sequence[1:], sizes[:k]+(sizes[k]+x,)+sizes[k+1:])
    yield from cuts(sequence[1:], sizes+(x,))


def expected(s, population, j):
    ways = sum(a*comb(population-w,j) for w,a in cuts(s))
    return Fraction(ways,comb(population,j))


def seed_and_lift():
    parts = list(split_parts(18))
    require(len(parts) == 33,len(parts))
    tri = (3,)*6
    a16 = sum(expected(tri,135,j) for j in range(16))+120*expected(tri,135,16)
    require(a16 < 19,a16)
    for j in range(16):
        upper = expected(tri,135,j+1)
        require(expected((3,3,3,3,6),134,j) == upper,j)
        require(all(expected(s,134,j) <= upper for s in parts if len(s) <= 5),j)
    limits = []
    for count in range(1,7):
        def bound(s):
            return 18*(len(s)-1)+sum(max(a*(18+x-2*a) for a in range(1+x//2))
                                     for x in s)
        limits.append(max(bound(s) for s in parts if len(s) == count))
    require(limits == [162,180,198,216,218,204],limits)
    print('Cycle lists',len(parts),'A16',a16,'lifting maxima',limits)


def unbalanced_and_repair():
    for w in range(-1,7):
        options = []
        for k in range(11):
            for seq in combinations_with_replacement(range(1,min(7,k-2)+1),k):
                if sum(seq)+k > 2*(w+1):
                    continue
                if sum(x*(x-1) for x in seq) >= 60-10*w+2*k:
                    options.append(seq)
        require(options == ([] if w<6 else
                [(),(2,)*4,(1,1,1,3,3),(1,1,2,2,3)]),options)
    print('Unbalanced multiplicity lists',len(options))
    pairs = 0
    for m in range(24,89):
        for n in range(2,m+1):
            top = (2*(m-1+min(44,88-n)))//17
            coef = Fraction(0)
            for i in range(1,6):
                u = next((j for j in range(1,10) if (j+1)*(20-2*i-j)>n),None)
                if u is None:
                    raise ValueError((m,n))
                coef += Fraction(u,i*(i+1))
                if Fraction(88,i+1)+top*coef < m:
                    break
            else:
                raise ValueError((m,n))
            pairs += 1
    print('Repair bound pairs with m >= 24',pairs)


def high_degree():
    # Scale the aggregate inequality by 154. x is 2X, y is 4X_3.
    n = 0
    for t in range(382,409,2):
        for x in range(176,2*t+1):
            y = max(88,3*x-2*t)
            lower = 154*(40*x+8*y)
            upper = 18*x*t-x*x-4*t*t+8*154*t
            require(lower > upper,(t,x))
            n += 1
    require(n == 8610,n)

    def g(t,a,d):
        return min(3*(2*d*d-18*(2*c+1)*d+154*c*(c+1)-((6-c)*(5-c)-16)*a)
                   -c*(c+1)*(a+462-t) for c in range(5))

    m = 0
    for t in range(410,443,2):
        budget = (2*t*t-1716*t+2400*154)//28
        for a in range(22,t+1):
            for d in range(max(1,44-a,(a+2)//3),1+min(a,budget-a)):
                require(g(t,a,d)+g(t,d,a)<0,(t,a,d))
                m += 1
    require(m == 4332,m)
    print('Higher-degree tests',n,m)


def tests(doc):
    require(expected((3,15),135,1) == Fraction(2,3),'one edge')
    require(list(split_parts(6)) == [(3,3),(6,)],'groups')
    require(len(set(degree_lists(2))) == 2,'graphs')
    for bad in [[0,0,0,1,0],[0,0,-1,0,0],[0,0,0,0,True],[1]]:
        try:
            valid_cost(bad,14)
        except ValueError:
            continue
        raise ValueError('malformed witness accepted')
    for item in doc['b5']:
        valid_cost(item,14)
    print('Small positive checks and four malformed witnesses passed')


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ('test','verify','reproduce'):
        raise SystemExit('usage: run.py test|verify|reproduce')
    doc = read_cert()
    tests(doc)
    if sys.argv[1] != 'test':
        unbalanced_and_repair()
        high_degree()
        seed_and_lift()
        verify_costs(doc, balanced_profiles())


if __name__ == '__main__':
    main()
