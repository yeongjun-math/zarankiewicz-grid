"""Exact checks and a labelled-line recovery example. Only Python 3.10+ is needed."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
import argparse
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def groups(q, lines, sizes):
    """Validate raw point lists, then infer parallel classes by disjointness."""
    normalized = []
    for line in lines:
        raw = tuple(line)
        require(len(raw) == q, "wrong number of entries")
        require(all(type(p) is int and 0 <= p < q * q for p in raw),
                "expected point labels from 0 through q^2-1")
        require(len(set(raw)) == q, "repeated point")
        normalized.append(frozenset(raw))
    require(len(normalized) == sum(sizes), "incorrect number of lines")
    require(len(set(normalized)) == len(normalized), "repeated line")
    classes = []
    for line in normalized:
        parallel = []
        for cls in classes:
            intersections = {len(other & line) for other in cls}
            require(intersections in ({0}, {1}), "inconsistent intersections")
            if intersections == {0}:
                parallel.append(cls)
        require(len(parallel) <= 1, "parallelism is not transitive")
        if parallel:
            parallel[0].append(line)
        else:
            classes.append([line])
    require(sorted(map(len, classes)) == sorted(sizes), "wrong class sizes")
    return sorted(classes, key=len)


def bipartition(points, edges):
    """Two-colour with signed components. An unjoined graph is inconclusive."""
    colour = {x: {x: 0} for x in points}
    for x, y in edges:
        a, b = colour[x], colour[y]
        flip = 1 ^ a[x] ^ b[y]
        if a is b:
            require(flip == 0, "odd cycle")
            continue
        if len(a) < len(b):
            a, b = b, a
        for z, sign in b.items():
            a[z] = sign ^ flip
            colour[z] = a
    joint = colour[min(points)]
    if len(joint) < len(points):
        return None
    return [frozenset(x for x in points if joint[x] == s) for s in [0, 1]]


def restore(q, lines):
    """Return (six recovered classes, three seeds) or None if the rule stalls."""
    require(type(q) is int and q >= 6, "order must separate the class sizes")
    seeds, *blocks = groups(q, lines, [3] + [q - 2] * 6)
    todo = set(range(6))
    while todo:
        for i in sorted(todo):
            rest = set(range(q * q)).difference(*blocks[i])
            graph = []
            for j, cls in enumerate(blocks + [seeds]):
                if i != j:
                    for line in cls:
                        ends = line & rest
                        require(len(ends) == 2, "wrong number of endpoints")
                        graph.append(tuple(ends))
            sides = bipartition(rest, graph)
            if sides:
                require(all(len(side) == q for side in sides), "unbalanced parts")
                blocks[i].extend(sides)
                todo.remove(i)
                break
        else:
            return None
    groups(q, [line for cls in blocks for line in cls] + seeds, [3] + [q] * 6)
    return blocks, seeds


def transversals(q, blocks):
    """Choose one point of each line of the first class using distinct later labels."""
    masks = [0] * (q * q)
    for j, cls in enumerate(blocks[1:]):
        for k, line in enumerate(cls):
            for point in line:
                masks[point] |= 1 << (j * q + k)
    first = [tuple(sorted(line)) for line in blocks[0]]

    def visit(indices, used, path):
        if not indices:
            yield frozenset(path)
            return
        options = [([x for x in first[k] if not used & masks[x]], k) for k in indices]
        points, k = min(options, key=lambda item: (len(item[0]), item[1]))
        for point in points:
            yield from visit(indices - {k}, used | masks[point], path + [point])

    return list(visit(set(range(q)), 0, []))


def completions(q, lines):
    """All completions after successful restoration at order 12 or test order 7.

    A return of None means the deletion rule stalled. An empty list means
    that six classes were restored, but there is no completion.
    """
    require(q in (7, 12), "the transversal criterion is restricted to 12 and test order 7")
    recovered = restore(q, lines)
    if recovered is None:
        return None
    blocks, seeds = recovered
    candidates = transversals(q, blocks)
    free = set(range(q * q)).difference(*seeds)
    point_lines = {x: [] for x in free}
    for line in candidates:
        if line <= free:
            for x in line:
                point_lines[x].append(line)
    planes = []

    def visit(uncovered, extra):
        if not uncovered:
            last = [line for line in candidates if all(len(line & h) == 1 for h in extra)]
            if len(last) != q * (q - 6):
                return
            lines = [line for cls in blocks for line in cls] + extra + last
            try:
                groups(q, lines, [q] * (q + 1))
            except ValueError:
                return
            planes.append(frozenset(lines))
            return
        x = min(uncovered, key=lambda x: (len(point_lines[x]), x))
        for line in point_lines[x]:
            if line <= uncovered:
                visit(uncovered - line, extra + [line])

    visit(free, list(seeds))
    return planes


def affine(q):
    """Small reference planes. At order nine use a+3b for a+b*t, t^2=-1."""
    require(q in (7, 9, 11, 13), "unsupported control order")

    def evaluate(m, x, c):
        if q != 9:
            return (m * x + c) % q
        a, b = m % 3, m // 3
        u, v = x % 3, x // 3
        return (a * u - b * v + c % 3) % 3 + 3 * ((a * v + b * u + c // 3) % 3)

    rows = [[q * x + y for y in range(q)] for x in range(q)]
    for m in range(q):
        rows.extend([[q * x + evaluate(m, x, c) for x in range(q)] for c in range(q)])
    return groups(q, rows, [q] * (q + 1))


def sample_input(plane, erased, selected):
    return [line for i, cls in enumerate(plane[:6])
            for j, line in enumerate(cls) if j not in erased[i]] + [plane[6][k] for k in selected]


def controls():
    plane = affine(7)
    # All six classes omit a line through 0, while seeds miss it.
    # Every residual graph has an isolated vertex.
    stalled = sample_input(plane, [(0, 1)] * 6, [1, 2, 3])
    require(completions(7, stalled) is None, "a stalled input was misinterpreted")
    good = sample_input(plane, [(i, i + 1) for i in range(6)], [0, 1, 2])
    original = frozenset(line for cls in plane for line in cls)
    require(completions(7, reversed(good)) == [original], "known plane not recovered")
    raw = list(good[0])
    failures = [[raw + [raw[0]]] + good[1:], [raw[:-1] + [raw[0]]] + good[1:],
                [raw[:-1] + [False]] + good[1:], [raw[:-1] + [49]] + good[1:],
                [good[1]] + good[1:], good[1:]]
    for bad in failures:
        try:
            restore(7, bad)
        except ValueError:
            continue
        raise ValueError("malformed input passed")
    try:
        bipartition(range(3), [(0, 1), (1, 2), (2, 0)])
    except ValueError:
        pass
    else:
        raise ValueError("triangle not rejected")
    print("Omit controls: 1 recovered plane, 1 stalled input, 6 malformed inputs and 1 odd cycle rejected")


def plane_checks():
    # Fixed integer recurrence for reproducible samples. No random inference.
    state = 932

    def choose(seq):
        nonlocal state
        state = (16807 * state) % 2147483647
        return seq[state % len(seq)]

    result = {}
    for q in (7, 9, 11, 13):
        plane = affine(q)
        pairs = list(combinations(range(q), 2))
        triples = list(combinations(range(q), 3))
        count = 0
        for _ in range(100):
            erasures = [choose(pairs) for _ in range(6)]
            indices = choose(triples)
            rows = sample_input(plane, erasures, indices)
            recovered = restore(q, rows)
            if recovered is None:
                continue
            blocks, seeds = recovered
            require(set(seeds) == {plane[6][k] for k in indices}, "wrong seed lines")
            require(all(set(blocks[i]) == set(plane[i]) for i in range(6)), "incorrect recovery")
            count += 1
        result[str(q)] = count
    return result


def check_crossings():
    # Balanced crossing cuts. Sort the four atom sizes only by their positions.
    mins = []
    for lower, cap in [(1, 16), (2, 24)]:
        possible = []
        for a, b, c in product(range(lower, 12), repeat=3):
            d = 12 - a - b - c
            if d >= lower and 5 <= a + b <= 7 and 5 <= a + c <= 7:
                possible.append(sum(max(1, 2 * r * (5 - r)) for r in [a, b, c, d]))
        require(min(possible) > cap, "crossing bound insufficient")
        mins.append(min(possible))
    return mins


def check_moments():
    # Verify the polynomial majorant in scaled integer form.
    coeff = [0] * 6
    for i, a in enumerate([-1, -1, 6]):
        for j, b in enumerate([-1, -1, 6]):
            coeff[i + j] += 7 * a * b
            coeff[i + j + 1] -= 5 * a * b
    moments = [Q(33), 0, Q(42, 5), Q(42, 125), Q(294, 125), 0]
    slopes = [0, 0, 0, 0, Q(24, 5), Q(6, 5)]
    u, v = [sum(a * b for a, b in zip(seq, coeff)) / Q(432) for seq in (moments, slopes)]
    require((u, v) == (Q(623, 1200), Q(89, 30)), "trace estimate changed")
    return [str((2 - u - Q(2 * (71 + 5 * b), 1320)) / v) for b in [0, 5]]


def check_cycles():
    # For a derangement, cycle lengths determine the mean. Work once per type.
    types = {()}
    for length in range(2, 13):
        types = {parts + (length,) * k for parts in types
                 for k in range(1 + (12 - sum(parts)) // length)}
    types = [parts for parts in types if sum(parts) == 12]
    subsets = list(combinations(range(12), 5))
    for parts in types:
        pairs = []
        for size in parts:
            k = len(pairs)
            pairs.extend((k + j, k + (j + 1) % size) for j in range(size))
        total = sum(sum(x in s and y in s for x, y in pairs) ** 2 for s in subsets)
        require(Q(total, len(subsets)) == 4 + Q(14 * parts.count(2), 99), "mean mismatch")
        require((300 + 132 * Q(total, len(subsets))) / 625 - 1 ==
                Q(203, 625) + Q(56 * parts.count(2), 1875), "mean trace mismatch")
    return [len(types), len(subsets)]


def arithmetic():
    coeff = [sum(w * comb(n, h) for n in range(6)) for h, w in [(3, 2), (4, 32), (5, 32)]]
    bound1 = Q(1, 2) + Q(5, 14) + Q(sum(coeff), 14**3)
    bound2 = Q(1, 2) + Q(1, 4) + Q(4, 60) + Q(sum(coeff), 4 * 60**2)
    eps = Q(4, 6**4) + Q(8, 6**5) + Q(5, 66) + Q(sum(coeff), 66**3)
    per_direction = (comb(12, 6) // 2 * (1 - eps) - 12 * 3) * 66**6
    require(per_direction.denominator == 1, "nonintegral count")
    g_coeff = (1 - Q(5, 66) - Q(5, 132) - Q(coeff[0], 66**2)
               - Q(3 * sum(coeff[1:]), 66**3) - Q(36, 6**5) - Q(8, 6**4))
    threshold = [str((Q(multiplier, 22) + Q(218, 220 * 6**4)) * size / g_coeff)
                 for multiplier, size in [(1, 1320), (5, 220)]]
    return {
        "minimum_crossing_boundaries": check_crossings(),
        "three_pair_coefficients": coeff,
        "failure_bounds": [str(bound1), str(bound2), str(eps)],
        "fixed_class_success_counts": [str(4 * 14**5 * (1 - bound1)), str(16 * 60**4 * (1 - bound2))],
        "per_D": int(per_direction),
        "all_D": 13 * int(per_direction),
        "strict_rigid_thresholds": threshold,
        "moment_thresholds": check_moments(),
        "cycle_types_and_subsets": check_cycles(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["test", "verify", "reproduce"])
    mode = parser.parse_args().mode
    if mode in ("test", "reproduce"):
        controls()
    if mode != "test":
        path = Path(__file__).resolve().parents[2] / "certificates" / "Omit" / "bounds.json"
        result = arithmetic()
        require(result == json.loads(path.read_text(encoding="utf-8")), "arithmetic certificate mismatch")
        print("Omit arithmetic:", json.dumps(result, sort_keys=True))
    if mode == "reproduce":
        outcomes = plane_checks()
        require(outcomes == {"7": 97, "9": 99, "11": 98, "13": 99}, "sample counts changed")
        print("Omit restored samples out of 100 per order:", json.dumps(outcomes, sort_keys=True))


if __name__ == "__main__":
    main()
