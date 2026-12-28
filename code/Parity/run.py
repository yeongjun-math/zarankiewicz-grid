"""Order-twelve parity test. Reconstruct the Gram matrices and run local exhaustion."""
import argparse
from fractions import Fraction as F
from itertools import product
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def check(ok):
    if not ok:
        raise ValueError("parity check failed")


def inverse(a):
    n = len(a)
    z = [[F(t) for t in row] + [F(i == j) for j in range(n)] for i, row in enumerate(a)]
    # Leading pivots are positive for the Gram matrices here.
    for i in range(n):
        check(z[i][i] > 0)
        z[i] = [x/z[i][i] for x in z[i]]
        for j in range(n):
            if j != i:
                z[j] = [x - z[j][i]*y for x, y in zip(z[j], z[i])]
    return [row[n:] for row in z]


def quadratic(a, v):
    return sum(x*y*t for x, row in zip(v, a) for y, t in zip(v, row))


def count_types(b, m):
    first = inverse([[23, b-1], [b-1, 23]])
    c = F(2, 22+b)
    second = inverse([[c + (6 if i == j == m else int(i == j or i == m or j == m))
                       for i in range(m+1)] for j in range(m+1)])
    count = 0
    for x, y, p in product(range(6), range(6), range(m+1)):
        if x+y+p > 5+m or (x == y == 0 and p != 1):
            continue
        v = [F(t)-F(x+y-2, 22+b) for t in [1]*p+[0]*(m-p)+[1]]
        q = 1 + quadratic(first, [x-1,y-1]) - quadratic(second,v)
        count += (q >= 0 and (m != 7 or q == 0))
    return count


def parse(s):
    rows = [list(map(int, r.split())) for r in s.splitlines()]
    check(all(len(r) == 8 for r in rows))
    check([(r[0],r[1]) for r in rows] ==
          [(b,m) for b in range(6) for m in range(3,8) if b == 0 or 5*m >= 18+2*b])
    for b,m,n,steps,left,tested,success,p in rows:
        check(0 < n <= 288 and steps > 0 and left >= 0 and 0 <= success <= tested)
        check(success == 0 or p <= 1)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["test", "verify", "reproduce"])
    mode = parser.parse_args().mode
    here = Path(__file__).resolve().parent
    record = (here.parents[1]/"certificates"/"Parity"/"counts.txt").read_text()
    rows = parse(record)
    for wrong in [record + record, record.split('\n', 1)[1], record.replace('768 1', '768 2')]:
        try:
            parse(wrong)
        except ValueError:
            continue
        raise ValueError("damaged record accepted")
    check(inverse([[2,1],[1,2]]) == [[F(2,3),F(-1,3)], [F(-1,3),F(2,3)]])
    # Test the first Gram count in smoke mode and all counts in the full modes.
    for b,m,n,*rest in (rows[:1] if mode == "test" else rows):
        check(count_types(b,m) == n)
    if mode == "test":
        print("Parity test passed. First profile only.")
        return
    with TemporaryDirectory() as td:
        exe = Path(td)/"gap"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",
                        "gap.cpp","-o",exe],cwd=here,check=True)
        output = subprocess.run([exe],stdout=subprocess.PIPE,text=True,check=True).stdout
        check(parse(output) == rows)
    print("Parity: all 19 cases excluded. Rational Gram counts agree.")


if __name__ == "__main__":
    main()
