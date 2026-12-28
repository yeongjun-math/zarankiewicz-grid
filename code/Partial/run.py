"""Optional integer checks of extension bounds for partial planes."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, isqrt
import sys


def ensure(test, constraint):
    if not test:
        raise ArithmeticError(constraint)


def line_limits(q):
    if type(q) is not int or q < 12:
        raise ValueError("integer order at least 12 required")
    first = (4 * q + 3) // 3
    if q < 20:
        return first, first, first
    second = (16 * q + 24) // 11
    return first, second, max(second, 50 * q // 33)


def parity_compatible(deficits):
    if (len(deficits) > 10 or any(type(d) is not int or not 2 <= d <= 11
                                  for d in deficits) or sum(deficits) != 24):
        raise ValueError("need up to ten integers in [2,11] summing to 24")
    return all(((d + 1) // 2) * (12 - d) <= 15 for d in deficits)


def test():
    ensure([line_limits(q)[2] for q in (12, 20, 39, 72)] == [17, 31, 59, 109],
           "threshold samples")
    ensure(parity_compatible((2, 2, 9, 11)), "valid parity sample")
    ensure(not parity_compatible((8, 8, 8)), "incompatible parity sample")
    for fn, arg in ((line_limits, 11), (line_limits, 20.0),
                    (parity_compatible, (12, 12)), (parity_compatible, (8, 8)),
                    (parity_compatible, (2,) * 12)):
        try:
            fn(arg)
        except ValueError:
            continue
        raise ArithmeticError("invalid parameter accepted")
    print("Extension arithmetic: samples and five invalid inputs checked")


def verify():
    for center, arms, determinant in (
            (3, ((2,), (2, 1), (2, 1)), 3), (4, ((2,), (3, 2), (3, 2, 1)), 2),
            (6, ((3,), (4, 2), (5, 4, 3, 2)), 1)):
        half = center * center
        schur, prod = 2, 1
        for arm in arms:
            path = (center,) + arm
            half += sum(v * (v - u) for u, v in zip(path, arm))
            prod *= len(path)
            schur -= Fraction(len(arm), len(path))
        ensure(half == 1 and prod * schur == determinant, "exceptional diagrams")
    dimensions = []
    for p in range(1, 21):
        for a in range(1, p // 2 + 1):
            b = p - a
            if a * b >= 2 * p + 42:
                dimensions.append((a, b))
                if p == 19:
                    for d in (3, 2 + b - a):
                        ensure(gcd(19 + (b - a) ** 2, d) == 1, "alignment at t=20")
    ensure(len(dimensions) == 10, "part sizes at t=20")
    ensure([m for m in range(63, 97) if 5*m*m - 24*34*m + 24*1386 <= 0]
           == list(range(80, 85)), "convex bound at t=21")
    ensure(all(5*u*u < 94*u + 184 for u in range(8, 21)), "nonintegral set")
    profiles = set()
    for n in range(3, 11):
        for data in combinations_with_replacement(range(2, 12), n):
            if sum(data) == 24 and parity_compatible(data):
                profiles.add(data)
    ensure(profiles == {(2, 11, 11), (2, 2, 9, 11), (2, 2, 10, 10),
                        (2,) * 7 + (10,), (2, 2, 2, 9, 9)}, "direction profiles")
    # Direction 10 is occupied, as are 10-h other directions.
    lower = []
    for h in range(1, 6):
        options = []
        for zeros in range(6):
            twos = 10 - h - zeros
            if 0 <= twos <= 7:
                active = [10] + [0] * zeros + [2] * twos
                options.append(sum((h + d + 1) // 2 for d in active))
        lower.append(min(options))
    ensure(lower == [19, 17, 23, 20, 23], "deficiency-ten forced costs")
    print("Root constants, 10 size pairs at t=20, t=21 inequalities and 5 profiles at 96 checked")


def full():
    basic = middle = outer = triples = 0
    for q in range(12, 1001):
        first, second, last = line_limits(q)
        for t in range(q + 2, last + 1):
            x = 2*q + 3 - t
            ensure(4*x - 2 > t and t < 2*q, "connectedness and uniqueness range")
            if t <= first:
                basic += 1
                ensure(2*t*x > (t + 1)**2, "bipartite capacity")
            elif t <= second:
                middle += 1
                b = (3*x + 1) // 2
                ensure(t*x > (3*(t-b)-q)*b + q-t+b, "smaller-part indicators")
                ensure(8*x >= 3*t and 2*t*x > 27**2, "intermediate range")
                ensure(t-q-2 > t-2*x+1, "deficiency three")
            else:
                outer += 1
                lo = 177*t // 200
                ensure(q >= 39 and t >= 59 and lo >= 52 and lo < q+x, "outer range")
                ensure(4*q*t*x > lo**2 * (2*q + 2*x - lo), "degree estimate")
                for p in range(lo+1, t+2):
                    triples += 1
                    ensure(4*t*(t-q-2) + 6*t*x - 3*p*p >
                           12*(q*(t+1-p)+t-p), "trace inequality")
                    if p <= t:
                        h = max(6 if p > 56 else 5, p//12+1)
                        ensure(2*(q+2-h)*h*(h-3) > p*p-2*t*x, "denominator estimate")
    ensure((middle, outer, triples) == (61684, 28162, 3311830), "parameter ranges")
    print(f"q=12 through 1000: {basic}, {middle}, {outer} order-deficit pairs by range")
    print(f"Outer range: {triples} triples of order, deficit and dimension")


def sgn(y):
    return (y>0)-(y<0)
def sign5(a,b):
    if a*b>=0: return sgn(a+b)
    return sgn(a)*sgn(a*a-5*b*b)
def rad(q,z):
    # sign of 10(Y-z), Y=phi*q-17*sqrt(q/5)
    a,b=5*q-10*z,5*q
    if sign5(a,b)<=0:return -1
    return sign5(a*a+5*b*b-5780*q,2*a*b)
def strict_radical_bound(q):
    l,r=-20*q,2*q
    while l+1<r:
        m=(l+r)//2
        if rad(q,m)>0:l=m
        else:r=m
    assert rad(q,l)>0 and rad(q,r)<=0
    # alternate dyadic bounds via two independent square roots
    d=2**96
    s=isqrt(5*d*d)
    u=isqrt(5*q*d*d)
    lo=5*q*(d+s)-34*(u+1)
    hi=5*q*(d+s+1)-34*u
    assert lo>10*l*d and (hi<10*r*d or rad(q,r)==0)
    return l

def compare_thresholds():
    better = []
    for q in range(12, 6001):
        # Upper bounds on integer t with each strict sign applied first.
        last = strict_radical_bound(q) + int(q >= 3900)
        reference = max(q+3, q-5+isqrt(4*(q+3)-1), q+(q+5)//6, last)
        if line_limits(q)[2] > reference:
            better.append(q)
    ensure(better == list(range(12, 5429)) + [5430,5432,5434], "finite comparison")
    print("Strict gains over the stated benchmarks: 12..5428 and 5430, 5432, 5434")


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in {"test", "verify", "reproduce"}:
        raise SystemExit("choose test, verify or reproduce")
    if sys.argv[1] in {"test", "reproduce"}:
        test()
    if sys.argv[1] in {"verify", "reproduce"}:
        verify()
        compare_thresholds()
    if sys.argv[1] == "reproduce":
        full()
