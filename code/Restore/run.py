"""Supplementary exact arithmetic in the partial signing arguments."""

import argparse
from itertools import combinations, product
from math import isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def compatible(rows, k):
    v = 1 + k * (k - 1) // 2
    require(len(rows) == v and all(len(row) == v for row in rows), "shape")
    for row in rows:
        require(all(type(x) is int and x in (-1, 0, 1) for x in row), "entry")
        require(dot(row, row) == k, "weight")
    for a, b in combinations(rows, 2):
        require(dot(a, b) == 0, "orthogonality")
        require(sum(bool(x * y) for x, y in zip(a, b)) == 2, "intersection")


def test():
    # The smallest illustrative signed design. No order-17 data are assumed.
    rows = [[0, 1, 1, 1], [1, 0, 1, -1], [1, -1, 0, 1], [1, 1, -1, 0]]
    compatible(rows, 3)
    bad = [rows[0], [1, 0, 1, 1], [1, 0, 0, 1], [1, 0, True, -1], [1, 0]]
    for replacement in bad:
        try:
            compatible([rows[0], replacement, *rows[2:]], 3)
        except ValueError:
            continue
        raise AssertionError("accepted invalid signed matrix")
    print("Signed 4 by 4 example accepted, five damaged examples rejected.")


def root_lines():
    # Twice each representative, using the eight-coordinate realization.
    lines = set()
    for a, b in combinations(range(5), 2):
        for sign in (2, -2):
            v = [0] * 8
            v[a], v[b] = 2, sign
            lines.add(tuple(v))
    for first in product((-1, 1), repeat=5):
        v = first + (1, 1, -1)
        if sum(v) % 4 == 0:
            lines.add(v)
    require(len(lines) == 36, "E6 coordinate count")
    vectors = sorted(lines)
    scaled = [[dot(x, y) for x in vectors] for y in vectors]
    require(all(v % 4 == 0 for row in scaled for v in row), "inner products")
    p = [[(v // 4)**2 for v in row] for row in scaled]
    for i, row in enumerate(p):
        require(row[i] == 4 and row.count(1) == 20 and sum(row) == 24, "degree")
        for j, other in enumerate(p):
            require(dot(row, other) == 6 * row[j] + 12, "trace estimate")
    print("36 E6 root lines, degree 20, outer-product Gram P^2 = 6P + 12J.")


def profiles():
    # Sparse coefficient extraction. Each deficiency is added with all
    # possible nonnegative multiplicities in order, without row labels.
    for t, expected in enumerate((1, 1, 12, 39, 92, 359), start=10):
        budget = 2 * t * (t - 10)
        states = {(0, 0, 0, 0, 0): 1}
        for f in range(3, 19):
            cost = f * (f - 2)
            nxt = {}
            for (s, w, x, y, z), count in states.items():
                for a in range(1 + (budget - s) // cost):
                    key = (s + a * cost, w + a * f, x + a * (f == 3),
                           y + a * (f == 4), z + a * (f == 5))
                    nxt[key] = nxt.get(key, 0) + count
            states = nxt
        total, minimum = 0, 154
        for (s, w, x, y, z), count in states.items():
            if s != budget:
                continue
            low, parity = divmod(18 * t - w, 2)
            require(not parity and low >= 0, "low row parity")
            total += count
            minimum = min(minimum, low)
            if t == 14 and low <= 84:
                require(x >= 19, "off-graph coordinate")
            if t == 15:
                require(low + 2*x >= 98, "small part capacity")
                if low <= 72:
                    require(x >= 34, "part of size four")
                if low <= 66:
                    require((x, y, z) in {(50, 0, 0), (45, 0, 1), (42, 3, 0)}
                            and 3*x + 8*y + 15*z == 150, "small components")
                    require(234 - 2*low > 2*x + 4*y + 5*z, "projection")
        require(total == expected, "profile count")
        require(minimum >= (78 if t <= 13 else 74 if t == 14 else 60), "minimum")
        print(f"t={t}: {total} numerical profiles, lowest low-row count {minimum}.")


def shifts():
    # For the graph on fourteen coordinates with one extra coordinate,
    # vary the actual signs and the occupied sides. Keep c > a only.
    found = set()
    for delta in range(0, 7, 2):
        for f, a in product((3, 4), (0, 1)):
            if delta == 6 and (f, a) != (3, 0):
                continue  # only the designated anchor is used here
            for row in product(((1, 1), (1, -1), (-1, 1), (-1, -1)), repeat=f-a):
                c = f - sum(x for x, side in row)
                if c <= a:
                    continue
                ell = sum(x * side for x, side in row) - delta*c
                disc = ell**2 - (14 + delta**2) * (c**2 - a**2)
                if disc >= 0:
                    found.add((delta, f, a, c, ell, disc))
    require(found == {(4, 3, 0, 2, -11, 1), (4, 4, 0, 2, -12, 24),
                      (6, 3, 0, 2, -15, 25)}, "exceptional rows")
    print("Exceptional rows (part difference, f, a, c, l, discriminant/4):",
          sorted(found))

    # The congruences for t=16 may be tested on one full residue system.
    for l in range(64):
        for a in range(64):
            if (a*a - l*l) % 64:
                continue
            modulus = 32 if a % 2 else 16 if a % 4 else 8
            require((a-l) % modulus == 0 or (a+l) % modulus == 0, "residue")
    for f, g in product(range(3, 17), range(5)):
        for ell in range(f % 2, min(f + 2*g, 17) + 1, 2):
            norm = ell**2 - 68*g
            if norm < 0 or (g == 0 and norm > 0):
                continue
            require(7*norm <= 9*f*(f-2), "projection estimate")
            if 7*norm == 9*f*(f-2):
                require(f == 9, "equality case")
    # In the 6+11 case, 6(2u/5)^2 + 11(2v/5)^2 <= 6.
    pairs = set()
    for u in range(1, isqrt(150 // 24) + 1):
        for v in range(1, isqrt(150 // 44) + 1):
            if (u - 2*v) % 5 and (u + 2*v) % 5:
                continue
            if 24*u*u + 44*v*v <= 150:
                pairs.add((u, v))
    require(pairs == {(2, 1)}, "exceptional shift")
    print("Connected-component congruences and exceptional 6+11 shifts checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("test", "verify", "reproduce"))
    action = parser.parse_args().mode
    test()
    if action != "test":
        root_lines()
        profiles()
        shifts()
