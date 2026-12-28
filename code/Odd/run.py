"""Exact orbit enumeration for the group of order 21. Python 3.10+, no input."""
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import isqrt
import sys

FOUR = range(4)
PERMS = tuple(permutations(FOUR))
FIXED = ((0, 1, 1, 1), (1, 0, 1, -1), (1, -1, 0, 1), (1, 1, -1, 0))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def transpose(a):
    return tuple(zip(*a, strict=True))


def ordered(prefix, row):
    """Once two adjacent columns differ, their order can never change."""
    return all(x <= y or any(r[i] != r[i + 1] for r in prefix)
               for i, (x, y) in enumerate(zip(row, row[1:])))


def top_data():
    # Store B by columns. Break only long-column symmetry at this step.
    data = defaultdict(list)
    profiles = [sorted(set(permutations(v))) for v in
                ((0, 0, 0, 1, 2, 2), (0, 0, 0, 1, 1, 2), (0, 0, 1, 1, 1, 1))]

    def build(a, b):
        i = len(a)
        if i == 4:
            data[a].append(transpose(b))
            return
        for j in range(-1, 4):
            x = tuple((i != k) + 3 * (k == j) for k in FOUR)
            expected = [14 - dot(x, v) for v in a]
            for y in profiles[0 if j < 0 else 1 if j == i else 2]:
                if ordered(b, y) and all(3 * dot(y, v) == z for v, z in zip(b, expected)):
                    build(a + (x,), b + (y,))
    build((), ())
    return data


def canonical(a, b):
    for p in PERMS:
        mat = tuple(tuple(a[i][j] for j in p) for i in p)
        cols = tuple(sorted(tuple(v[i] for i in p) for v in b))
        if (mat, cols) < (a, b):
            return False
    return True


@cache
def nonnegative(n, total, norm):
    if total < 0 or norm < 0 or total ** 2 > n * norm or norm > total ** 2:
        return ()
    if n == 0:
        return ((),)
    return tuple((x,) + t for x in range(isqrt(norm) + 1)
                 for t in nonnegative(n - 1, total - x, norm - x*x))


def signs(row):
    return product(*(range(-m, m + 1, 2) for m in row))


def bottom(a, b, c, unsigned, bounds=None):
    # a,b contain the top rows of the two submatrices. The left bottom
    # submatrix c is already specified. Complete the lower right corner.
    mode = int(unsigned)
    choices = []
    for i, x in enumerate(c):
        target = 18 + 40*mode - 3*dot(x, x)
        rows = (nonnegative(6, 18 - sum(x), target) if unsigned else
                (v for v in signs(bounds[i]) if dot(v, v) == target))
        wanted = tuple(14*mode - dot(r, x) for r in a)
        choices.append([v for v in rows if tuple(dot(r, v) for r in b) == wanted])
        if not choices[-1]:
            return

    def extend(d):
        i = len(d)
        if i == 6:
            yield d
            return
        for y in choices[i]:
            if unsigned and ((i and c[i] == c[i-1] and y < d[-1]) or
                             not ordered(b + d, y)):
                continue
            if all(dot(y, v) + 3*dot(c[i], c[j]) == 42*mode for j, v in enumerate(d)):
                yield from extend(d + (y,))
    yield from extend(())


def conference(a):
    choices = []
    for i in FOUR:
        v = tuple((-2 if m == 4 else 1)*s for m, s in zip(a[i], FIXED[i]))
        choices.append(tuple(v[:i] + (z,) + v[i+1:] for z in
                             ((-3, 3) if a[i][i] else (0,))))
    return product(*choices)


@cache
def signed_border(e, b):
    def visit(f):
        i = len(f)
        if i == 4:
            yield f
            return
        target = 18 - dot(e[i], e[i])
        for y in signs(b[i]):
            if 3*dot(y, y) != target:
                continue
            if any(z < 0 and not any(row[j] for row in f) for j, z in enumerate(y)):
                continue
            if all(dot(e[i], e[j]) + 3*dot(y, row) == 0 for j, row in enumerate(f)):
                yield from visit(f + (y,))
    return tuple(visit(()))


def projections():
    data = top_data()
    triples = supports = winners = signed = 0
    out = set()
    for a, possibilities in data.items():
        for cols in possibilities:
            if not canonical(a, cols):
                continue
            b = transpose(cols)
            for c in data.get(transpose(a), []):
                triples += 1
                index = max(range(6), key=lambda i: sum(c[i]))
                for d in bottom(a, b, c, True):
                    supports += 1
                    before = signed
                    for e in conference(a):
                        for f in signed_border(e, b):
                            for gt in signed_border(transpose(e), transpose(c)):
                                g = transpose(gt)
                                for h in bottom(e, f, g, False, d):
                                    signed += 1
                                    out.add((a, b, e, f, c[index], d[index],
                                             g[index], h[index]))
                    winners += signed > before
    totals = (triples, supports, winners, signed, len(out))
    require(totals == (116, 40, 6, 280, 22), f"matrix totals {totals}")
    print("Triples, unsigned, signable at orbit level, signed, projections:", *totals)
    return sorted(out)


# Points are encoded by 7*t+x. For the four fixed blocks only the
# fibre t=0 is stored. A signed subset is a tuple of (position, sign).
AFFINE = tuple(tuple((m*x + a) % 7 for x in range(7))
               for m in (1, 2, 4) for a in range(7))


def subsets(size, n, value):
    require(0 <= n <= size and abs(value) <= n and (n-value) % 2 == 0,
            "bad signed count")
    for support in combinations(range(size), n):
        for pos in combinations(support, (n+value)//2):
            yield tuple((x, 1 if x in pos else -1) for x in support)


def transform(row, perm):
    return tuple(sorted((perm[x], s) for x, s in row))


def fixed_tables(big, pairs):
    options = [list(subsets(7, n, v)) for n, v in pairs]
    if not big:
        for opts in options:
            opts[:] = [r for r in opts if transform(r, AFFINE[7]) == r]
        yield from product(*options)
        return
    # Use the largest seed first. A tie in its orbit is resolved by
    # minimizing the remaining three seeds under its stabilizer.
    i = max(FOUR, key=lambda k: pairs[k][0])
    for seed in options[i]:
        images = [(transform(seed, g), g) for g in AFFINE]
        if any(r < seed for r, g in images):
            continue
        options_i = options[:]
        options_i[i] = [seed]
        for rows in product(*options_i):
            if all(tuple(transform(r, g) for r in rows) >= rows
                   for image, g in images if image == seed):
                yield rows


@cache
def top_options(big, pairs):
    result = []
    for rows in fixed_tables(big, pairs):
        mask = 0
        count = 0
        for k, (r, s) in enumerate(combinations(rows, 2)):
            for (x, u), (y, v) in product(r, s):
                for m in ((1, 2, 4) if big else (1,)):
                    mask |= 1 << (14*k + 2*(m*(x-y) % 7) + (u != v))
                    count += 1
        if mask.bit_count() == count:
            result.append((mask, rows))
    return tuple(result)


@cache
def self_options(big, n, value, normalize):
    # For every ordered pair, find all nonidentity maps carrying
    # the second point to the first. A repeated bit is a conflict.
    out = []
    for row in subsets(21 if big else 7, n, value):
        if normalize and any(transform(row, g) < row for g in AFFINE):
            continue
        mask = 0
        count = 0
        for (x, u), (y, v) in product(row, repeat=2):
            for b in (((x//7 - y//7) % 3,) if big else (0, 1, 2)):
                index = 7*b + ((x - (1 << b)*y) % 7)
                if index:
                    mask |= 1 << (2*(index-1) + (u != v))
                    count += 1
        if mask.bit_count() == count:
            out.append((mask, row))
    return tuple(out)


@cache
def long_options(big, rows, n, value, normalize):
    # Bits 0..39 record self intersections. Bits 40..95 record
    # intersections with a translated fixed block.
    slots = {}
    count = sum(map(len, rows))
    for x, u in product(range(21 if big else 7), (-1, 1)):
        m = 1 << (x//7)
        z = 0
        for i, row in enumerate(rows):
            for y, v in row:
                z |= 1 << (40 + 14*i + 2*((x - m*y) % 7) + (u != v))
        slots[x, u] = z if z.bit_count() == count else -1
    out = set()
    for mask, choice in self_options(big, n, value, normalize):
        for point in choice:
            z = slots[point]
            if z < 0 or z & mask:
                break
            mask |= z
        else:
            out.add(mask)
    return tuple(sorted(out))


def possible(parts, used=0):
    if not parts:
        return True
    best = min(range(len(parts)), key=lambda i: len(parts[i]))
    for m in parts[best]:
        if used & m:
            continue
        new = used | m
        reduced = []
        for i, opts in enumerate(parts):
            if i == best:
                continue
            allowed = [x for x in opts if not (x & new)]
            if not allowed:
                break
            reduced.append(allowed)
        else:
            if possible(reduced, new):
                return True
    return False


def placements(key):
    a, b, e, f, c, d, g, h = key
    anchor = c.index(2)
    cols = transpose(tuple(x + y for x, y in zip(a, b)))
    vals = transpose(tuple(x + y for x, y in zip(e, f)))
    options = [top_options(j >= 4, tuple(zip(col, val)))
               for j, (col, val) in enumerate(zip(cols, vals))]
    order = sorted(range(10), key=lambda j: len(options[j]))
    totals = [0, 0]

    def assign(selected, used):
        if len(selected) == 10:
            require(used.bit_count() == 84, "incomplete fixed-block intersections")
            totals[0] += 1
            parts = [long_options(j >= 4, table, (c+d)[j], (g+h)[j], j == anchor)
                     for j, table in zip(order, selected)]
            if possible(parts):
                totals[1] += 1
            return
        for mask, table in options[order[len(selected)]]:
            if not mask & used:
                assign(selected + (table,), used | mask)
    assign((), 0)
    return tuple(totals)


def test():
    require(possible([(1, 2), (2,), (4,)]), "disjoint selection missed")
    require(not possible([(1, 2), (1, 2), (1, 2)]), "collision accepted")
    require(len(self_options(False, 2, 0, True)) == 2, "affine normalization")
    require(len(self_options(True, 1, 1, False)) == 21, "regular action")
    require(len(list(fixed_tables(False, ((3, 3),) + ((0, 0),)*3))) == 2,
            "order-three invariance")
    require(nonnegative(2, 5, 13) == ((2, 3), (3, 2)), "norm recursion")
    for bad in ((7, 3, -5), (7, 2, 1), (7, 8, 0)):
        try:
            list(subsets(*bad))
        except ValueError:
            continue
        raise ValueError("invalid signed count accepted")
    print("Small positive and negative tests passed.")


def main():
    require(len(sys.argv) == 2 and sys.argv[1] in ('test', 'verify', 'reproduce'),
            "expected test, verify or reproduce")
    test()
    if sys.argv[1] == 'test':
        return
    results = [placements(k) for k in projections()]
    expected = [40]*8 + [64]*8 + [190]*2 + [260]*2 + [720]*2
    require(sorted(x for x, _ in results) == expected, f"placement counts {results}")
    print("Fixed-block tables:", sum(x for x, _ in results))
    print("Tables admitting the selected long row:", sum(y for _, y in results))
    require(not any(y for _, y in results), "a long row remains")


if __name__ == '__main__':
    main()
