"""Independent constructions and auxiliary arithmetic for the 58 by 58 proofs."""
from __future__ import annotations

import argparse
import csv
from io import StringIO
from itertools import combinations, product
from pathlib import Path

WITNESS = Path(__file__).resolve().parents[2] / "certificates" / "Rect" / "marks.csv"


def demand(test: bool, reason: str):
    if not test:
        raise ValueError(reason)


def pair(k: int) -> int:
    return k * (k - 1) // 2


def coordinates():
    """Represent both points and line coefficients by normalized triples."""
    labels = [(0, 0, 1)] + [(0, 1, a) for a in range(7)]
    labels += [(1, a, b) for a in range(7) for b in range(7)]
    plane = [(i, j) for i, (a, b, c) in enumerate(labels)
             for j, (x, y, z) in enumerate(labels) if (a*x + b*y + c*z) % 7 == 0]
    demand(len(plane) == 456, "projective incidence count")
    # The origin and the ideal points for six slopes.
    points = [labels.index((0, 0, 1))] + [labels.index((1, s, 0)) for s in range(6)]
    # Six vertical lines x=t and two lines x+y=t.
    lines = [labels.index((1, 0, 7-t)) for t in range(1, 7)]
    lines += [labels.index((1, 1, 7-t)) for t in (1, 2)]
    demand(all((i, j) not in plane for i in lines for j in points), "incident choice")
    extension = [(57, 57)]
    for index, line in enumerate(lines):
        extension.append((line, 57))
        if index < len(points):
            extension.append((57, points[index]))
    return plane + extension


def encode(entries):
    return "row,column\n" + "".join(f"{i},{j}\n" for i, j in entries)


def parse(data: str, size: int, count: int):
    rows = csv.reader(StringIO(data), strict=True)
    demand(next(rows, None) == ["row", "column"], "bad header")
    result = []
    used = set()
    for line in rows:
        demand(len(line) == 2, "entry width")
        demand(all(s.isascii() and s.isdecimal() for s in line), "integer required")
        i, j = map(int, line)
        demand(i < size and j < size, "index out of range")
        demand((i, j) not in used, "duplicate mark")
        result.append((i, j))
        used.add((i, j))
    demand(len(result) == count, "wrong number of marks")
    return result


def masks(entries, size):
    rows, cols = [0]*size, [0]*size
    for i, j in entries:
        rows[i] |= 1 << j
        cols[j] |= 1 << i
    return rows, cols


def count(axis):
    return sum(pair((a & b).bit_count()) for a, b in combinations(axis, 2))


def diagonal(entries):
    # There is one north-west to south-east diagonal per rectangle.
    cells = set(entries)
    return sum(i < h and x < y and (i, y) in cells and (h, x) in cells
               for i, x in entries for h, y in entries)


def witness(entries):
    demand(entries == coordinates(), "different construction or prefix order")
    observed = []
    for e in range(459, 473):
        rows, cols = masks(entries[:e], 58)
        t = count(rows)
        demand(t == count(cols) == diagonal(entries[:e]) == (e-458)**2 // 4,
               f"rectangle count at {e}")
        observed.append(t)
    return observed


def validate_local(rows, cols, k):
    """Evaluate the two-column lemma using row intersections for its cross term."""
    n = len(rows)
    demand(n == k*k-k+2 == len(cols), "local dimensions")
    u = [k-x.bit_count() for x in rows]
    delta = sum(u)
    t = count(rows)
    uses = [0]*n
    eligible = []
    for i, j in combinations(range(n), 2):
        c = (cols[i] & cols[j]).bit_count()
        if c >= 2:
            eligible.append((i, j, c))
            uses[i] += pair(c)
            uses[j] += pair(c)
    demand(sum(uses) == 2*t, "columns vs rows")
    for i, j, c in eligible:
        x, y = cols[i], cols[j]
        v, w = k-x.bit_count(), k-y.bit_count()
        lower = (c-1)*(k-c-v-w) - c - v*w - delta
        lower += sum(a for h, a in enumerate(u) if not (x | y) >> h & 1)
        census = uses[i] + uses[j] - 2*pair(c)
        left, right = x & ~y, y & ~x
        while left:
            a = rows[left.bit_length()-1]
            left ^= 1 << (left.bit_length()-1)
            bits = right
            while bits:
                b = rows[bits.bit_length()-1]
                bits ^= 1 << (bits.bit_length()-1)
                overlap = (a & b).bit_count()
                census += pair(overlap)
                lower += (overlap == 0)
        demand(lower <= census <= t-pair(c), "local inequality")
    return len(eligible)


def degree_ten():
    """Test the five pointwise inequalities and all admissible summary ranges."""
    for outside in (0, 1):
        for v in range(1, 9):
            for a in range(8+outside-v):
                w = v*(a-3-2*outside)
                line = a*(1-outside)
                if a+v <= 6+outside:
                    demand(23*w <= 11*v + 2*pair(a) + 3*line, "first column bound")
                demand(max(7*w-4*v, 17*w-24*v) <= pair(a) + 2*line, "column bounds")
    for u in range(1, 9):
        for b in range(9-u):
            excess = u*(b-3)
            demand(10*excess <= 15*u + pair(b) + 15*(u+b == 8), "first row bound")
            demand(27*excess <= 66*u + 2*pair(b), "second row bound")
    margins = []
    for m, n in product(range(4, 13), range(2, 15)):
        c = pair(m) + n
        h = pair(n+1)
        for F, f in product((0, 1), range(m+1)):
            penalty = max(F*n, (f > 0)*m, (f >= 4)*(2*m-6))
            required = 2*m + n + 6 + penalty
            limits = [(4*(n-2) + c + 4*m+2)//7, (24*(n-2) + c + 4*m+2)//17]
            if not F:
                limits.append((11*(n-2) + 2*c + 6*m+3)//23)
            row = min((15*(m+f) + h)//10, (66*m+2*h)//27)
            margins.append(required - min(limits) - row)
    demand((len(margins), min(margins)) == (2106, 1), "degree ten margin")
    return len(margins), min(margins)


def moments():
    # Every difference here is quadratic in each variable separately.
    # Equality at three distinct values of each variable gives an identity.
    for M, r in product((0, 1, 2), repeat=2):
        m = M-r
        S = 8*m+M
        B0 = m*m+7*m+M
        g2 = (6*M+r-30)**2 - 58*(B0+30) + S*S
        g3 = (58*(6*M+r-38) + 3*S)**2 - (58*51-9)*(58*(B0+38) - S*S)
        demand(g2 == 75+(M-15)*(59*M+61-16*r)+106*r+7*r*r, "gap at 466")
        demand(g3 == 58*(58282+(M-16)*(3594*M+5412-984*r)+2315*r+325*r*r),
               "gap at 467")
    for full in (0, 1):
        for a in range(8):
            for v in range(1, 8+full-a):
                demand(20*v*(a-4) <= (10+15*full)*v + 2*pair(a), "weight at 467")


def small_tests():
    cells = [(0, 0), (0, 1), (1, 0), (1, 1)]
    demand(parse(encode(cells), 2, 4) == cells, "round trip")
    demand(count(masks(cells, 2)[0]) == diagonal(cells) == 1, "unit rectangle")
    invalid = ["0,0\n0,0", "1,1\n2,0", "-1,1\n0,1", "0,0", "0,1\n1,2,3", "0,1\n1.0,1"]
    for data in invalid:
        try:
            parse("row,column\n" + data, 2, 2)
        except ValueError:
            continue
        raise RuntimeError("invalid input accepted")
    demand(validate_local(*masks(cells, 4), 2) == 1, "local test pair")
    print("Rect unit rectangle and six malformed inputs passed")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=("test", "verify", "reproduce", "emit"))
    mode = cli.parse_args().mode
    if mode == "emit":
        print(encode(coordinates()), end="")
        return
    small_tests()
    if mode == "test":
        return
    records = parse(WITNESS.read_text(encoding="ascii"), 58, 472)
    print("Rect upper counts 459..472", *witness(records))
    moments()
    print("Rect degree-ten tuples and minimum margin", *degree_ten())
    if mode == "reproduce":
        demand(WITNESS.read_bytes() == encode(coordinates()).encode("ascii"),
               "noncanonical certificate bytes")
        total = 0
        for mask in range(1 << 16):
            rows = [(mask >> (4*i)) & 15 for i in range(4)]
            cols = [sum(((row >> j) & 1) << i for i, row in enumerate(rows))
                    for j in range(4)]
            total += validate_local(rows, cols, 2)
        demand(total == 102912, "four by four coverage")
        print("Rect 65536 small boards, eligible column pairs", total)


if __name__ == "__main__":
    main()
