"""Check the local lists and integer inequalities at 89 nonconstant blocks."""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import lcm
import sys


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def admissible(degrees):
    # Necessary conditions from top subsets. No graphicality oracle is used.
    a = sorted(degrees, reverse=True)
    if sum(a) % 2 or min(a, default=0) < 0:
        return False
    for i in range(1, len(a) + 1):
        if sum(a[:i]) > i*(i-1) + sum(min(i, j) for j in a[i:]):
            return False
    return True


def check_negative():
    histogram = []
    for k in range(11):
        count = 0
        for z in combinations_with_replacement(range(8), k):
            if k+sum(z) > 16 or not admissible([1+x for x in z]):
                continue
            if sum(x*(x-1) for x in z) < 2*k + 2*max(0, sum(z)-6):
                continue
            check(not z or (min(z) == 0 and max(z) >= 4), z)
            count += 1
        histogram.append(count)
    check(histogram == [1,0,0,0,0,0,2,4,5,5,2], histogram)
    print('Negative at degree eleven', histogram)


@lru_cache(None)
def local(other):
    # Enumerate labelled assignments, then collapse identical multisets.
    choices = [range(4)] + [range(min(x,3)+1) for x in other]
    result = set()
    for z in product(*choices):
        excess = sum(x*(x-1) for x in z)-12
        if excess < 10-z[0]-z[0]%2:
            continue
        full = tuple(sorted(z+(0,)*(11-len(z)), reverse=True))
        if admissible([1+x for x in full]):
            result.add((excess,full))
    return frozenset(result)


def profiles():
    # Insert edges in every possible way, keeping sorted tuples.
    states = [{(0,)*9}]
    for _ in range(7):
        nxt = set()
        for a in states[-1]:
            for i in range(9):
                for j in range(i):
                    b = list(a)
                    b[i] += 1
                    b[j] += 1
                    nxt.add(tuple(sorted(b,reverse=True)))
        states.append(nxt)
    lists = [sorted(a for a in row if admissible(a)) for row in states]
    check([len(g) for g in lists] == [1,1,2,5,9,16,27,42], 'graph lists')
    check(all(not local(x) for row in lists[:4] for x in row), 'small side')
    all_pairs = [(x,y) for i in range(4) for x in lists[i] for y in lists[7-i]
                 if 1 not in y and (1 not in x or local(y))]
    check(len(all_pairs)==13, all_pairs)
    kept = []
    for x,y in all_pairs:
        check(sum(i<=1 for i in x)*sum(i<=1 for i in y) >= 18, (x,y))
        left = tuple(filter(bool,x))
        right = tuple(filter(bool,y))
        if left==(1,1) and right==(2,)*6:
            check(all(e==6 and z.count(0)>z.count(3) for e,z in local(y)), y)
        elif left==(1,)*4 and right==(3,3,2,2):
            check(all(e<=10 and z.count(0)>=6 for e,z in local(y)), y)
            check({z for e,z in local(y) if e==10}=={(3,3,3,2,2)+(0,)*6}, y)
        else:
            kept.append((x,y))
    check(len(kept)==11, kept)
    print('Profiles before and after intersection tests', len(all_pairs), len(kept))
    return kept


SCALE = lcm(*range(1,15))
WEIGHTS = [(4,4,1,-1),(1,0,0,-1),(160,8,1,-145),
           (3024,172,43,-2895),(249,32,4,-189),(8756,2316,193,-2001)]


def cost_values(coeff):
    check(len(coeff)==4 and all(type(n) is int for n in coeff), "input vector")
    a,b,c,e = coeff
    values = {i:a+b*i+c*i*i+e*(i%2) for i in range(-10,9)}
    check(e<=0 and min(values.values())>=0, coeff)
    return values


@lru_cache(None)
def best(pair, coeff):
    f = cost_values(coeff)
    sums = {0:0}
    for arm,other in [pair, pair[::-1]]:
        low = 1 + sum(x<=1 for x in other)
        for x in arm:
            if x==1:
                allowed = {z.count(0) for _,z in local(other) if z.count(0)>=low}
            elif not x:
                allowed = set(range(low,11)) - {9}
            else:
                allowed = range(1,x+11)
            nxt = {}
            for v in allowed:
                check(1<=v<=14,(x,v))
                add = f[x]*(SCALE//v)
                for i,w in sums.items():
                    if i+v not in nxt or w+add<nxt[i+v]:
                        nxt[i+v] = w+add
            sums = nxt
    return sums


def verify():
    check_negative()
    pairs = profiles()
    check({sum(i*i-2*i+i%2 for i in x+y) for x,y in pairs}=={0,8,16}, "slacks")
    for odd, indices in [(42,(0,1)),(50,(0,1,2)),(58,(0,1,3,4,5))]:
        use = [(x,y) for x,y in pairs if
               sum(i*i-2*i+i%2 for i in x+y)<=odd-42]
        check(len(use)=={42:2,50:7,58:11}[odd], (odd,len(use)))
        pending = set(range(19,90))
        for index in indices:
            coeff = WEIGHTS[index]
            bound = SCALE*sum(a*b for a,b in zip(coeff,(154,62,626,odd)))
            for u in pending.copy():
                target = 16+2*u
                if all(target not in best(p,coeff) or
                       u*best(p,coeff)[target]>bound for p in use):
                    pending.remove(u)
        check(not pending,(odd,pending))
        print('Odd count bound',odd,'profiles',len(use),'covered',71)


def test():
    check(admissible([2,2,2]) and not admissible([2,2,0]), 'graphs')
    check(not local((1,1)+(0,)*7), 'one edge')
    for bad in [(1,0,0,1),(0,0,-1,0),(1,0,0),(1,0,False,0)]:
        try:
            cost_values(bad)
        except ValueError:
            continue
        raise ValueError('invalid cost accepted')
    check(cost_values(WEIGHTS[0])[-1]==0, 'first weight')
    print('Graph and cost tests passed')


if __name__ == '__main__':
    if len(sys.argv)!=2 or sys.argv[1] not in ('test','verify','reproduce'):
        raise SystemExit('usage: run.py test|verify|reproduce')
    test()
    if sys.argv[1]!='test':
        verify()
