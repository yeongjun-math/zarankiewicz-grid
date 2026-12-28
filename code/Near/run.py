"""Auxiliary exact checks for missing columns and propagation at order 36.

All inequalities are proved in the report. No array or isomorphism class
is counted by the propagation table. No third-party code is required.
"""
from argparse import ArgumentParser
from csv import reader
from itertools import product
from math import comb
from pathlib import Path


TABLE = Path(__file__).resolve().parents[2] / "certificates/Near/propagation.csv"
HEADER = "v t m e n f p Q b0 gap".split()


def require(truth, description):
    if not truth:
        raise ValueError(description)


def cutoff(v):
    # At v = 11 one proves the small-cost exclusion first.
    return 3 if v == 11 else (35 - v) // (5 if v < 10 else 6)


def raw_cases():
    # Start with a rectangle of integers and filter the defining bounds.
    for m, t, v in product(range(1, 36), range(17), range(12)):
        if v + t <= 17 and m + t <= 35 and m + v + cutoff(v) >= 16:
            yield v, t, m


def remains(case):
    v, t, m = case
    n = 16 - int(v != 0) - cutoff(v)
    return m * (n - t) + t <= 35 and (t <= 10 or m <= 5)


def row(case):
    v, t, m = case
    e = cutoff(v)
    n = 16 - int(v != 0) - e
    f = (35 - t) // m
    p = max(15, 51 - v - e - m - t) - f
    tau = 18 - t - v
    q = p - tau
    b = max(16 - t - f, q - t, 0)
    return v, t, m, e, n, f, p, q, b, b * q + tau - 35


def load(path):
    with path.open(newline="", encoding="ascii") as source:
        table = reader(source, strict=True)
        require(next(table, []) == HEADER, "unexpected header")
        result = []
        for cells in table:
            require(len(cells) == len(HEADER), "wrong number of columns")
            require(all(x.isdecimal() and x == str(int(x)) for x in cells),
                    "bad nonnegative integer")
            result.append(tuple(map(int, cells)))
        return result


def check(rows):
    universe = list(raw_cases())
    expected = {c for c in universe if remains(c)}
    require(len(universe) == 3577 and len(expected) == 710, "case counts")
    seen = set()
    for record in rows:
        require(len(record) == 10 and all(type(x) is int for x in record),
                "ten integer fields required")
        v, t, m, e, n, f, p, q, b, gap = record
        key = v, t, m
        require(key in expected and key not in seen, "invalid or repeated key")
        seen.add(key)
        require(e == cutoff(v) and n + e + int(v > 0) == 16, "cost and propagation")
        require(m * f <= 35 - t < m * (f + 1), "wrong integer quotient")
        require(p + f == 15 + max(0, 36 - v - e - m - t), "wrong clean count")
        require(q + f == max(v + t - 3, 33 - e - m), "wrong second bound")
        require(b == max(0, 16 - t - f, q - t), "wrong multiplicity")
        require(p >= 0 and b > 0 and gap == b * q - 17 - v - t and gap > 0,
                "insufficient gap")
    require(seen == expected, "incomplete coverage")
    require(min(r[-1] for r in rows) == 3, "wrong minimum")


def test():
    good = [row(c) for c in raw_cases() if remains(c)]
    check(good)
    damaged = list(good)
    damaged[0] = (*good[0][:-1], 0)
    for bad in [good[1:], good + [good[0]], damaged, [(True,) * 10]]:
        try:
            check(bad)
        except ValueError:
            continue
        raise RuntimeError("invalid certificate accepted")
    # Directly partition the words at k = 8, without a multinomial formula.
    counts = [0] * 4
    for word in product("LCR", repeat=7):
        left, right = word.count("L"), word.count("R")
        if min(left, right):
            for i, flag in enumerate([right >= 2, right >= 2 and left == 1,
                                      min(left, right) >= 2, max(left, right) >= 2]):
                counts[i] += int(flag)
    require(counts == [1491, 399, 1092, 1890], "word partition")


def additional_checks():
    # This is a finite illustration of inequalities proved uniformly on paper.
    for k in range(8, 95):
        a = b = c = d = 0
        for left in range(1, k - 1):
            for right in range(1, k - left):
                multiplicity = comb(k - 1, left) * comb(k - 1 - left, right)
                a += multiplicity * (right >= 2)
                b += multiplicity * (right >= 2 and left == 1)
                c += multiplicity * (left >= 2 and right >= 2)
                d += multiplicity * (left >= 2 or right >= 2)
        require(a == 3**(k-1) - 2**k - (k-1)*2**(k-2) + k, "column preservation")
        require(b == (k-1) * (2**(k-2) - k + 1), "column only")
        require(c == 3**(k-1) - (k+1)*2**(k-1) + k*k-k+1, "both")
        require(d == 3**(k-1) - 2**k + 1 - (k-1)*(k-2), "either")
    for v in range(11, 17):
        for t in range(18 - v):
            require(4 * (11 - t) + t + v > 35, "large center")
            common = 17 - (35 - v) // (22 - v)
            require(common >= 14, "common columns")
            if v > 11:
                require(common * 16 - 35 + v > 36 * (t + 1), "missed rows")
            else:
                require(4 * common > 35 - v, "branch cost")
    for missing in (28, 29):
        a = 37 - missing
        isolates = missing * (missing - 2) // a
        singletons = missing * (a + 2) - isolates
        require(singletons * a * (a - 1) > isolates * (isolates - 1), "Gram bound")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("test", "verify", "reproduce"))
    args = parser.parse_args()
    if args.mode == "test":
        test()
        print("Near tests passed, including four malformed tables and k = 8 words.")
        return
    rows = load(TABLE)
    check(rows)
    if args.mode == "reproduce":
        generated = sorted(row(c) for c in raw_cases() if remains(c))
        require(rows == generated, "reconstruction mismatch")
        additional_checks()
        print("Near labelled counts for 8 <= k <= 94 and auxiliary bounds agree.")
    print("Near order 36 propagation: 3577 raw, 710 retained, 0 feasible, least gap 3.")


if __name__ == "__main__":
    main()
