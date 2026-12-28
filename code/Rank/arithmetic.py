"""Optional exact arithmetic checks for the geometric bounds at rank 70."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, comb


def local_cases():
    for d, e, f, u, v in product(range(11), range(3), range(2),
                                  range(17), range(9)):
        if u < 6*e or v < 5*f:
            continue
        for a in range(d + 1):
            if a and v == 0:
                continue
            if 9*d + 2*a + 6*u + 12*v > 96:
                continue
            if d-a > comb(u, 2) or (e == 1 and d-a > comb(u-5, 2)):
                continue
            yield d, e, f, a, u, v


def projections():
    for n in range(4, 10):
        t, s = 66*n, 36*n*(n+10)
        a, b = divmod(5*(n-1), 11)
        v = 72*n*((n+5)**2 + 11*a*a + b*(2*a+1)) - (6*n)**3
        if n <= 6:
            rank = ceil((t + Q((12*t-s)**2, 12*s-v))/12)
        else:
            u = 11*(n-6)
            rank = u + ceil(Q((t-12*u)**2, s-144*u))
        if n == 9:
            rank = max(rank, 66-3)
        d = 12*n-1-rank
        proj = 144*(1 + Q((n-1)**2, d))
        if n <= 6:
            bound = Q(108*n + 54*n*(n-1), proj-36*n)
        else:
            sigma = [21, 30, 45][n-7]
            c = 63*(n-1) if n < 9 else 498
            main = 36*n - Q(27*n*n, 20)
            bound = Q(144*n-main+54*(sigma-Q(n*n, 40))+n*c, proj-main)
        yield d, bound


def arithmetic():
    table = list(local_cases())
    eq = [case for case in table
          if 21*case[0] + 48*case[1] + 84*case[2] >= 147]
    if sorted(eq) != [(3, 0, 1, 3, 0, 5), (7, 0, 0, 0, 5, 0),
                      (7, 0, 0, 7, 0, 1), (7, 0, 0, 7, 1, 1)]:
        raise ValueError("local equality types")
    if max(7*d + 20*e + 42*f for d,e,f,*_ in table) != 63:
        raise ValueError("second local inequality")
    points, z = [], 1
    for r in range(1, 6):
        points.append((z-1)//2)
        z = 3*z + 2*3**(2*r)
    if points != [0, 10, 112, 1066, 9760]:
        raise ValueError("orthogonal space")
    dims, bounds = zip(*projections())
    if dims != (11, 17, 24, 31, 38, 44) or bounds != (
            Q(55, 6), Q(765, 47), Q(378, 13), Q(104160, 2879),
            Q(15865, 338), Q(64240, 1131)):
        raise ValueError("projection arithmetic")
