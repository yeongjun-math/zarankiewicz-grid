"""Test the deficient-neighbour placements in the 471-mark equality proof."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "certificates/High/471.txt"
RECORD = ROOT / "certificates/Eq/placements.txt"


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def pairs(seq, width):
    require(len(seq) % 2 == 0, "unpaired deficit")
    result = tuple(zip(seq[::2], seq[1::2]))
    for u, b in result:
        require(1 <= u <= 3 and 0 <= b <= min(8-u, width), "bad deficient profile")
    return result


def deficit(profile):
    return sum(u for u, _ in profile)


def read_graph(line):
    blocks = line.split("|")
    require(len(blocks) == 5, "wrong number of fields")
    fields = [tuple(map(int, part.split())) for part in blocks]
    (m, n), excess, q, p, masks = fields
    require(excess == (0, 0), "placement test only handles zero excess")
    require(7 <= n <= m <= 10, "unsupported dimensions")
    rows, cols = pairs(q, n), pairs(p, m)
    require((deficit(rows), deficit(cols)) == (m-7, n-7), "degree totals")
    require(len(masks) == m and any(masks), "expected nonempty long graph")
    require(all(0 <= x < 1 << n for x in masks), "mask out of range")
    B = tuple(frozenset(j for j in range(n) if x >> j & 1) for x in masks)
    dual = tuple(frozenset(i for i, y in enumerate(B) if j in y) for j in range(n))
    require(max(map(len, B + dual)) <= 9, "long degree exceeds nine")
    return B, dual, rows, cols


@lru_cache(maxsize=None)
def all_sets(n, size):
    return tuple(map(frozenset, combinations(range(n), size)))


def options(B, n, rows, cols):
    """Exhaust labelled placements, removing nonnegative terms first."""
    k = len(rows)
    room = 22 - 7*deficit(rows) - k + comb(k, 2) - sum(comb(v, 2) for v, _ in cols)
    choices = []
    for _, size in rows:
        candidates = []
        for X in all_sets(n, size):
            cost = sum(comb(len(X & Y), 2) for Y in B)
            if cost <= room:
                candidates.append((cost, X))
        choices.append(candidates)
    for group in product(*choices):
        slack = room - sum(cost for cost, _ in group)
        if slack < 0:
            continue
        placement = tuple(X for _, X in group)
        slack -= n - len(set().union(*placement))
        slack -= sum(comb(len(X & Y), 2) for X, Y in combinations(placement, 2))
        if slack >= 0:
            yield placement


def families(B):
    """Delete any initial segment of the degree >=2 vertices, and try isolates."""
    ordered = sorted(range(len(B)), key=lambda i: -len(B[i]))
    high = sum(len(row) >= 2 for row in B)
    suffixes = [frozenset(ordered[i:]) for i in range(high+1)]
    return suffixes, frozenset(i for i in ordered if not B[i])


def support_term(B, A, F):
    return (sum(6 + len(B[i]) for i in A)
            - sum(bool(B[i] & B[j] & F) for i, j in combinations(sorted(A), 2)))


def extra(B, rows, placement, A, F):
    """Cost assigned to deficient rows, including their effect on selected columns."""
    answer = 0
    for idx, ((u, b), X) in enumerate(zip(rows, placement)):
        answer -= u * len(X & F)
        misses = 0
        for i, Y in enumerate(B):
            common = X & Y
            k = len(common)
            outside = len(common - F)
            if i in A:
                misses += not common
                answer += comb(max(k-1, 0), 2) + comb(outside, 2)
            else:
                answer += outside * (k-1)
        answer += max(0, misses - 7 * (8-u-b))
        for Y in placement[:idx]:
            common = X & Y
            answer += len(common - F) * (len(common)-1)
    return answer


def classify(graph):
    B, dual, rows, cols = graph
    left = list(options(B, len(dual), rows, cols))
    if not left:
        return "deletion"
    right = list(options(dual, len(B), cols, rows))
    if not right:
        return "deletion"
    row_sets, iso_row = families(B)
    col_sets, iso_col = families(dual)
    cuts = [(row_sets[0], iso_col), (iso_row, col_sets[0])]
    cuts.extend(product(row_sets, col_sets))
    # For each left assignment keep a bit set of compatible right assignments.
    allowed = [(1 << len(right)) - 1] * len(left)
    for A, F in cuts:
        room = 84 - support_term(B, A, F) - support_term(dual, F, A)
        rcost = [extra(dual, cols, Y, F, A) for Y in right]
        compatible = {}
        for i, X in enumerate(left):
            if not allowed[i]:
                continue
            budget = room - extra(B, rows, X, A, F)
            if budget not in compatible:
                compatible[budget] = sum(1 << j for j, cost in enumerate(rcost)
                                          if cost <= budget)
            allowed[i] &= compatible[budget]
        if not any(allowed):
            return "support"
    require(rows == ((1, 6),) and not cols and len(B) == 8 and len(dual) == 7
            and sorted(map(len, dual)) == [0]*6+[5], "unresolved graph")
    return "star"


def inspect(data):
    counts = Counter()
    lines = data.splitlines()
    require(len(lines) == len(set(lines)), "repeated graph records")
    for i, line in enumerate(lines, 1):
        try:
            counts[classify(read_graph(line))] += 1
        except ValueError as exc:
            raise ValueError(f"record {i}: {exc}") from exc
    require(counts["star"] > 0, "missing star")
    return (f"records {sum(counts.values())}\n"
            f"deletion {counts['deletion']}\nsupport {counts['support']}\n"
            f"star {counts['star']}\n")


def star_certificate(data):
    """Interpret exactly the exterior graph records of the 48-rectangle test."""
    lines = data.splitlines()
    require(len(lines) == len(set(lines)) == 18, "wrong number of distinct lines")
    require(lines.pop() == "totals 1864 6825074 1706 8373871 17", "wrong totals")
    for line in lines:
        parts = line.split("|")
        require(len(parts) == 5, "malformed groups")
        (m, n), excess, q, p, masks = [list(map(int, item.split())) for item in parts]
        require(8 <= n <= m <= 10 and excess == [0, 0], "unexpected degrees")
        require(q == [1, 6]*(m-8) and p == [1, 6]*(n-8), "unexpected profile")
        require(len(masks) == m and all(0 <= w < (1 << n) for w in masks), "bad mask")
        h = sum(w.bit_count() for w in masks)
        require(h in (5, 6), "unexpected number of edges")
        nonzero = [w for w in masks if w]
        require(len(nonzero) == 1 or (len(nonzero) == h and len(set(nonzero)) == 1),
                "not a star")


def check_exterior(full):
    expected = (ROOT / "certificates/Eq/range.txt").read_text(encoding="ascii")
    star_certificate(expected)
    if full:
        import os
        import subprocess
        import tempfile
        with tempfile.TemporaryDirectory() as folder:
            exe = Path(folder) / "range"
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                            "-Wall", "-Wextra", "-Wpedantic",
                            str(ROOT / "code/Eq/range.cpp"), "-o", str(exe)], check=True)
            neg = subprocess.run([str(exe), "bad"], capture_output=True)
            require(neg.returncode == 2 and not neg.stdout, "invalid argument accepted")
            result = subprocess.run([str(exe)], check=True, encoding="ascii", capture_output=True)
            require(result.stdout == expected, "exterior records differ")
        print("Eq: regenerated 17 exterior stars")
    else:
        print("Eq: checked 17 exterior star records")


def exterior_tests():
    data = (ROOT / "certificates/Eq/range.txt").read_text(encoding="ascii")
    star_certificate(data)
    for bad in (data.replace("8 8 |", "7 8 |", 1),
                data.replace("1 6 |", "1 5 |", 1),
                data.replace("1 1 1 1 1 ", "1 1 1 1 2 ", 1),
                data.replace("8373871", "0")):
        try:
            star_certificate(bad)
        except ValueError:
            continue
        raise RuntimeError("invalid exterior record accepted")


def embedded_checks():
    """Independent arithmetic checks for the small tables in embedded equality."""
    first, second, equality = [], [], set()
    for d in range(1, 9):
        f, g = [], []
        for h in range(9-d):
            f.append(2*comb(h, 2) + 6 + 17*(d-1) - 4*d*h)
            g.append(comb(h, 2) + 6 + 15*(d-1) - 3*d*h)
            if g[-1] == 0:
                equality.add((d, h))
        first.append(min(f))
        second.append(min(g))
    require(first == [0, 3, 0, 5, 20, 45, 80, 125], "first slack")
    require(second == [0, 0, 1, 9, 24, 46, 75, 111], "second slack")
    require(equality == {(1, 3), (1, 4), (2, 6)}, "equality cases")
    for u, expected in [(13, [144, 138, 116, 84, 48, 14, 2]),
                        (14, [172, 162, 136, 100, 60, 22, 8, 1])]:
        t = (u-2)**2 // 4
        values = []
        for y in range(u//2+1):
            row = []
            for x in range(min(y, 5)+1):
                spare = t - x*comb(7-y, 2) - y*comb(7-x, 2)
                row.append(2*(comb(u-x, 2) + comb(u-y, 2) - t)
                           - spare - 6*(u-x-y))
            values.append(min(row))
        require(values == expected, "isolated-component table")


def test():
    exterior_tests()
    embedded_checks()
    star = "8 7 | 0 0 | 1 6 | | 1 1 1 1 1 0 0 0"
    require(classify(read_graph(star)) == "star", "positive test failed")
    for bad in (star+" 0", star.replace("1 6", "1 8"), star.replace("1 6", "2 6"),
                star.replace("1 6", "6"), star[:-1]+"128", star.replace("0 0 |", "1 0 |"),
                star.replace("1 6", "1 a"), "", star + " |"):
        try:
            read_graph(bad)
        except ValueError:
            continue
        raise RuntimeError("accepted malformed graph")
    try:
        inspect(star + "\n" + star)
    except ValueError:
        pass
    else:
        raise RuntimeError("accepted duplicate record")
    for c in range(10):
        for selected in range(c+1):
            for chosen in (False, True):
                actual = sum(max(0, 2 - int(chosen) - (i < selected) - (j < selected))
                             for i, j in combinations(range(c), 2))
                formula = comb(c-selected, 2) if chosen else (c-selected)*(c-1)
                require(actual == formula, "rectangle-loss formula")
    print("Eq: star accepted, malformed and duplicate inputs rejected, local losses checked")


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ("test", "verify", "reproduce"):
        raise SystemExit("usage: python3 code/Eq/run.py test|verify|reproduce")
    if sys.argv[1] == "test":
        test()
    else:
        summary = inspect(SOURCE.read_text(encoding="ascii"))
        require(summary == RECORD.read_text(encoding="ascii"), "placement counts differ")
        print(summary, end="")
        check_exterior(sys.argv[1] == "reproduce")


if __name__ == "__main__":
    main()
