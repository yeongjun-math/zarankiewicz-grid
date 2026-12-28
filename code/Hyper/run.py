"""Exact checks for reconstruction from a dense family of triples.

Run from the repository root with test, verify or reproduce.
Only standard-library Python 3.10+ is used. None of the universal
reconstruction results depends on finite examples.
"""
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pair(u, v):
    return (u, v) if u < v else (v, u)


def pair_sets(q, v, missing):
    """Check raw nonedges before forming sets. Enforce the all-pairs bound."""
    require(type(q) is int and q >= 2 and type(v) is int, "invalid parameters")
    require(q * q + 1 < v <= q * q + q + 1, "wrong deletion range")
    cs = {ij: set(ij) for ij in combinations(range(v), 2)}
    for row in missing:
        require(type(row) in (tuple, list) and len(row) == 3, "wrong row shape")
        require(all(type(x) is int and 0 <= x < v for x in row), "invalid point")
        i, j, k = sorted(row)
        require(i < j < k, "repeated point")
        require(k not in cs[i, j], "repeated triple")
        cs[i, j].add(k)
        cs[i, k].add(j)
        cs[j, k].add(i)
    require(max(map(len, cs.values())) <= q + 1, "codegree below threshold")
    return {key: frozenset(entry) for key, entry in cs.items()}


def plane_check(q, lines):
    """Check the plane axioms on numbered points, independent of construction."""
    n = q*q+q+1
    require(len(lines) == n and len(set(lines)) == n, "bad line count")
    require(all(len(line) == q+1 and line <= set(range(n)) for line in lines),
            "bad line size or point")
    seen = Counter(pair(i, j) for line in lines for i, j in combinations(line, 2))
    require(len(seen) == comb(n, 2) and set(seen.values()) == {1}, "bad pair multiplicity")
    require(all(len(a & b) == 1 for a, b in combinations(lines, 2)), "bad intersection")


def recover(q, v, missing):
    """Return observed traces and the completed plane, or raise ValueError."""
    cs = pair_sets(q, v, missing)
    n = q*q+q+1
    full = [d for d in set(cs.values()) if len(d) == q+1 and
            all(cs[pair(i, j)] == d for i, j in combinations(d, 2))]
    traces = set()
    for ij, c in cs.items():
        inside = set()
        for d in full:
            cross = d & c
            if len(cross) == 1:
                inside.update(cross)
        require(inside.issuperset(ij), "missing endpoints")
        traces.add(frozenset(inside))
    require(len(traces) == n, "wrong number of traces")
    lines = sorted(traces, key=lambda row: sorted(row))
    for t in range(v, n):
        seed = next((row for row in lines if len(row) == q), None)
        require(seed is not None, "no one-point step")
        lines = [row | {t} if row == seed or row.isdisjoint(seed) else row for row in lines]
    plane_check(q, lines)
    for row in traces:
        for i, j in combinations(row, 2):
            require(row <= cs[pair(i, j)], "edge mapped onto a line")
    return traces, lines


def check_eleven():
    tokens = Path("certificates/Hyper/eleven.txt").read_text(encoding="ascii").split()
    require(len(tokens) == 35 and all(len(row) == 3 and set(row) <= set("0123456789A")
                                      for row in tokens), "malformed witness")
    triples = [tuple(int(c, 11) for c in row) for row in tokens]
    require(triples == sorted(triples) and all(i < j < k for i, j, k in triples),
            "witness is not in canonical order")
    cs = pair_sets(3, 11, triples)
    require(Counter(11-len(v) for v in cs.values()) == {7: 51, 8: 3, 9: 1}, "degrees")
    nonedges = {frozenset(row) for row in triples}
    colors = []
    for x in range(11):
        rest = sorted(set(range(11)) - {x})
        def adjacent(i, j):
            return frozenset((x, i, j)) not in nonedges
        require(not any(all(adjacent(i, j) for i, j in combinations(group, 2))
                        for group in combinations(rest, 5)), "five-clique")
        # An independent set has size <= 3 since each vertex misses <= 2 others.
        parts = {u: [] for u in rest}
        for size in (1, 2, 3):
            for group in combinations(rest, size):
                if not any(adjacent(i, j) for i, j in combinations(group, 2)):
                    parts[group[0]].append(frozenset(group))

        @lru_cache(maxsize=None)
        def chromatic(remaining):
            if not remaining:
                return 0
            return 1+min(chromatic(remaining-part)
                         for part in parts[min(remaining)] if part <= remaining)
        colors.append(chromatic(frozenset(rest)))
    require(colors == [5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5], "wrong chromatic numbers")
    reject(recover, 3, 11, triples)
    print("11 points, 35 nonedges, 130 edges, 55 pair degrees, 2772 link subsets,",
          "link chromatic numbers", *colors, "embedding rejected")


def check_core(e):
    """Build each 29-point exceptional graph from a block description."""
    a = 12-e
    i, j, k, l, w, z, y, u, p = groups = [
        set((g, t) for t in range(s))
        for g, s in enumerate((5, a-5, 5, a-5, e, e, e, e, 5-2*e))]
    points = set().union(*groups)
    closed = {v: set() for v in points}
    for clique in [i | j, k | l, i | w, j | z, k | y, l | u]:
        for v in clique:
            closed[v].update(clique)
    for first in (w, z):
        for second in (y, u):
            clique = first | second | p
            for v in clique:
                closed[v].update(clique)
    triples = [row for row in combinations(points, 3)
               if all(v not in closed[t] for v, t in combinations(row, 2))]
    require(len(triples) == (627 if e == 1 else 580), "independent triples")
    require(all(set.union(*(closed[x] for x in row)) == points for row in triples),
            "independent four-set")
    require(max(map(len, closed.values())) == 12, "closed degree")
    # Count isolated points and positive degrees in the complementary link.
    patterns = Counter(tuple(sorted(len(s - closed[x]) for x in s))
                       for s in closed.values() if len(s) == 12)
    if e == 1:
        expected = {(0,)*5 + (1,)*6 + (6,): 10, (0,)*6 + (1,)*5 + (5,): 12,
                    (0,) + (5,)*6 + (6,)*3 + (7,)*2: 2}
    else:
        expected = {(0,)*5 + (2,)*5 + (5,)*2: 20, (0,)*2 + (5,)*6 + (7,)*4: 8}
    require(patterns == expected, "link neighbourhood types")
    print("29 points, e =", e, "independent triples", len(triples),
          "saturated closed neighbourhoods", sum(patterns.values()))


def generated_plane(q):
    """Affine coordinates plus infinity, with binary extension fields at 4 and 8."""
    require(q in (2, 3, 4, 5, 7, 8), "unsupported test order")
    mod = {4: 0b111, 8: 0b1011}.get(q)

    def affine(m, x, b):
        if mod is None:
            return (m*x+b) % q
        result = b
        while x:
            if x & 1:
                result ^= m
            x >>= 1
            m <<= 1
            if m & q:
                m ^= mod
        return result

    r = range(q)
    lines = [frozenset([q*q+m] + [q*x+affine(m, x, b) for x in r]) for m in r for b in r]
    lines.extend(frozenset([q*q+q] + [q*x+y for y in r]) for x in r)
    lines.append(frozenset(range(q*q, q*q+q+1)))
    plane_check(q, lines)
    return lines


def positive(q, lines, deleted, omit=False):
    """Exercise recognition from triples, checking traces on the original labels."""
    points = sorted(set(range(q*q+q+1)) - set(deleted))
    relabel = dict(zip(points, range(len(points))))
    traces = {frozenset(relabel[t] for t in line if t in relabel) for line in lines}
    missing = {triple for row in traces for triple in combinations(sorted(row), 3)}
    if omit:
        budget = {ij: q+1-len(line) for line in traces for ij in combinations(sorted(line), 2)}
        for row in combinations(range(len(points)), 3):
            if row not in missing and all(budget[ij] for ij in combinations(row, 2)):
                missing.add(row)
                break
        else:
            raise ValueError("no admissible extra omission")
    actual, _ = recover(q, len(points), sorted(missing))
    require(actual == traces, "different traces")


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("expected a rejection")


def test():
    positive(2, generated_plane(2), [2])
    positive(5, generated_plane(5), [1, 5, 6], omit=True)
    for bad in ([[0, 1, 1]], [[0, 1, 2], [2, 1, 0]], [[0, 1, 11]], [[0, 1]],
                [[False, 1, 2]], [[0, 1., 2]], [[0, 1, 2], [0, 1, 3], [0, 1, 4]]):
        reject(pair_sets, 3, 11, bad)
    print("2 reconstruction tests and 7 malformed or over-budget inputs passed")


def verify():
    check_eleven()
    for e in (1, 2):
        check_core(e)
    totals = [comb(157-b, 3)-157*comb(13, 3)+13*b*comb(12, 2)-11*comb(b, 2)+comb(b, 3)
              for b in range(8)]
    require(totals == [587808, 576576, 565488, 554544, 543744, 533088, 522576, 512208],
            "order-12 count mismatch")
    print("Conditional edge maxima for order 12", *totals)


def reproduce():
    test()
    verify()
    count = 0
    for q in (2, 3, 4, 5, 7, 8):
        lines = generated_plane(q)
        trials = 0
        for b in range(q):
            # Exhaustive through q=4. Larger orders use a collinear and a bent sample.
            if q <= 4:
                sets = combinations(range(len(lines)), b)
            else:
                sets = sorted({tuple(range(b)), tuple(q*t+(t*t % q) for t in range(b))})
            for deleted in sets:
                positive(q, lines, deleted)
                trials += 1
        print("order", q, "positive trace tests", trials)
        count += trials
    require(count == 8+92+1562+8+12+14, "deletion coverage mismatch")
    print("positive deletion tests", count)


if __name__ == "__main__":
    actions = {"test": test, "verify": verify, "reproduce": reproduce}
    if len(sys.argv) != 2 or sys.argv[1] not in actions:
        raise SystemExit("usage: python3 code/Hyper/run.py test|verify|reproduce")
    actions[sys.argv[1]]()
