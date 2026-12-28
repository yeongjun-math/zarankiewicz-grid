"""Exact finite witnesses and regression tests for the tensor appendix."""

import argparse
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path


def require(truth, message):
    if not truth:
        raise ValueError(message)


def read_board(raw):
    lines = raw.splitlines()
    require(len(lines) == 134, "row count")
    rows = []
    for line in lines:
        words = line.split()
        require(6 <= len(words) <= 12 and all(t.isascii() and t.isdigit() for t in words),
                "row length or token")
        points = [int(t) for t in words]
        require(all(x < 134 for x in points), "point outside 0..133")
        require(all(s < t for s, t in zip(points, points[1:])), "unordered or duplicate")
        rows.append(set(points))
    return rows


def incidence(rows, n):
    """Return column neighbours and reject any repeated point pair."""
    cols = [set() for _ in range(n)]
    seen = set()
    for i, row in enumerate(rows):
        for s in row:
            cols[s].add(i)
        for pair in combinations(sorted(row), 2):
            require(pair not in seen, "rectangle")
            seen.add(pair)
    return cols


def walks(rows, cols, i):
    by_end = defaultdict(list)
    for s in rows[i]:
        for j in cols[s]:
            for z in rows[j]:
                by_end[z].append((s, j))
    return by_end


PATTERN = [[[(3, 3), (4, 4)], [(3, 3)], [(4, 4)]],
           [[(5, 3)], [(5, 3)], [(48, 33), (83, 11)]],
           [[(6, 4)], [(6, 48), (105, 73)], [(6, 4)]]]


def check_witness(rows):
    cols = incidence(rows, 134)
    sizes = [len(s) for s in rows + cols]
    require(min(sizes) == 6 and max(sizes) == 12, "degree bounds")
    require(sum(map(len, rows)) == 1129, "weight")
    require(sum(len(s) < 12 for s in rows) == 133 and max(map(len, cols)) < 12,
            "deficient vertex counts")
    all_walks = []
    for i in range(134):
        paths = walks(rows, cols, i)
        require(len(paths) == 134, "unsaturated or isolated vertex")
        if i < 3:
            for z in range(3):
                require(z not in rows[i] and sorted(paths[z]) == PATTERN[i][z],
                        "nine-cell list")
                all_walks.extend((i, s, j, z) for s, j in paths[z])
    return all_walks


def cyc(n, shifts):
    return [{(i + d) % n for d in shifts} for i in range(n)]


def edit(rows, delete, insert=()):
    out = [r.copy() for r in rows]
    for i, z in delete:
        out[i].remove(z)
    for i, z in insert:
        require(z not in out[i], "duplicate insertion")
        out[i].add(z)
    return out


def det(rows, omit=(-1, -1)):
    """Rational elimination on the indicated minor, preserving row order."""
    a = [[Fraction(int(z in row)) for z in range(len(rows)) if z != omit[1]]
         for i, row in enumerate(rows) if i != omit[0]]
    val = Fraction(1)
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            val = -val
        pivot = a[i][i]
        val *= pivot
        for y in range(i + 1, len(a)):
            if a[y][i]:
                coeff = a[y][i] / pivot
                for x in range(i, len(a)):
                    a[y][x] -= coeff * a[i][x]
    require(val.denominator == 1, "nonintegral determinant")
    return int(val)


def signatures(rows):
    n = len(rows)
    cols = incidence(rows, n)
    paths = [walks(rows, cols, i) for i in range(n)]
    holes = [(i, z) for i in range(n) for z in range(n) if z not in rows[i]]
    hist = Counter(len(paths[i][z]) for i, z in holes)
    add = [(i, z) for i, z in holes if not paths[i][z]]
    return (sorted(map(len, rows)), sorted(map(len, cols))), hist, add, paths


def smith():
    cases = [
        (8, [0, 1, 3], [(0, 3), (6, 1), (7, 0)],
         [(0, 0), (0, 1), (1, 2), (2, 3)], (0, 2), [3],
         [(0, 0), (0, 2)], -6, [[-3, 2], [-2, 3]], [4, 20, 15, 4]),
        (14, [0, 1, 4, 6], [(0, 0), (0, 1), (1, 7), (5, 5)],
         [(0, 0), (0, 4), (9, 1), (9, 9), (13, 13)], (0, 13), [1, 4],
         [(2, 13), (10, 7)], 1104, [[-19, -40], [32, 3]], [4, 7, 36, 63, 34]),
    ]
    for n, shifts, da, db, new, short, cuts, target, minors, hist in cases:
        base = cyc(n, shifts)
        require(set(map(len, incidence(base, n))) == {len(shifts)}, "cyclic board")
        a, b = edit(base, da), edit(base, db, [new])
        labels = []
        for board, pair in zip((a, b), minors):
            degrees, h, adds, _ = signatures(board)
            labels.append(degrees)
            require(h == dict(enumerate(hist)), "histogram")
            require(det(board) == target and [det(board, cut) for cut in cuts] == pair
                    and gcd(*pair) == 1, "Smith data")
        require(labels[0] == labels[1], "degree disagreement")
        superset = edit(b, [], adds)
        require([z for z in range(n) if sum(z in row for row in superset) < len(shifts)]
                == short, "noncompletion witness")


def central():
    board = cyc(14, [0, 1, 4, 6])
    f = edit(cyc(13, [0, 1, 3, 9]) + [set()],
             [(0, 0), (1, 1), (12, 2)],
             [(13, z) for z in range(3)] + [(i, 13) for i in (0, 1, 12)])
    require(not signatures(f)[2], "saturation of base")
    cases = [
        (edit(board, [(0, 0), (7, 7)]), [[0, 3], [3, 0]], [(0, 0), (7, 7)], 0),
        (edit(f, [(3, 6)]), [[3, 3], [3, 0]], [(3, 6)], 1),
        (edit(f, [(12, 13), (4, 4)], [(4, 13)]), [[3, 1], [1, 2]], [], 2),
    ]
    for rows, expected, allowed, target in cases:
        degs, _, add, path = signatures(rows)
        require(all(d == [3] * 2 + [4] * 12 for d in degs), "degree signature")
        require(add == allowed, "addable cells")
        X, Y = [[i for i in reversed(range(14)) if len(side[i]) < 4]
                for side in (rows, incidence(rows, 14))]
        require([[len(path[i][z]) for z in Y] for i in X] == expected, "walk matrix")
        m = edit(rows, [], add)
        # Count new rectangles directly without assuming m is admissible.
        costs = {(i, z): sum(len((row & m[i]) - {z}) for h, row in enumerate(m)
                             if h != i and z in row) for i, z in add}
        size = 2 + len(add)
        cm = [[1] * size for _ in range(size)]
        for j, (i, z) in enumerate(add):
            cm[X.index(i)][j] = cm[2 + j][len(add) + Y.index(z)] = costs[i, z]
        optimum = min(sum(cm[t][v] for t, v in enumerate(order))
                      for order in permutations(range(size)))
        require(optimum == target, "assignment minimum")


def gadget(right, left, middle):
    """Build the sparse edited incidence structure directly in its final state."""
    k = 1 + right + left + middle
    a = range(1, right + 1)
    b = range(right + 1, right + left + 1)
    c = range(right + left + 1, k)
    # Row 0 is L and point 0 is p. Row k is the extra line at p.
    rows = [set([0, *a, *c])] + [{i} for i in a] + [{0, i} for i in b]
    rows.extend({0, k + t} for t, i in enumerate(c))
    rows.append({0})
    aux = {}
    for j in b:
        aux[j] = len(rows)
        row = {j}
        for i in a:
            z = k + middle + b.index(j) * right + a.index(i)
            rows[i].add(z)
            row.add(z)
        rows.append(row)
    n = k * (k - 1) + 2
    cols = incidence(rows, n)
    require(len(rows) <= n and max(map(len, rows + cols)) <= k, "sparse size or degree")
    x = [*a, *c] + ([0] if left > 1 else [])
    y = [*b, *c] + ([0] if right > 1 else [])
    gamma = {i: 1 - 2 * (t % 2) for t, i in enumerate(c)}
    full_l = {(i, s): 1 for i in x for s in rows[i] if i in a or s == 0}
    full_r = {(j, z): 1 for z in y for j in ((z, aux[z]) if z in b else (0,))}
    neg_l, neg_r = full_l.copy(), full_r.copy()
    if 0 in x:
        neg_l[0, 1] = -1
    if 0 in y:
        neg_r[k, 0] = -sum(gamma.values())
        for i, sign in gamma.items():
            neg_r[i, 0] = sign
            neg_l[i, k + c.index(i)] = -sign
    count = 0
    for i in x:
        table = walks(rows, cols, i)
        for z in y:
            edges = table[z]
            count += len(edges)
            if (i in a and z == 0) or (i == 0 and z in b) or (i in c and z == i):
                require(len(edges) == 1, "walk at a deletion")
            for lw, rw in ((full_l, full_r), (neg_l, neg_r)):
                weights = [lw.get((i, s), 0) * rw.get((j, z), 0) for s, j in edges]
                if lw is full_l or z not in rows[i]:
                    require(weights.count(1) == 1 and all(w >= 0 for w in weights),
                            "representative failure")
                else:
                    require(sum(weights) == 0, "failed cancellation")
    return 1, len(x) * len(y), count


def middle_rank(rows, x, y):
    points = sorted(set.union(*(rows[i] for i in x)))
    pivots = {}
    for row in rows:
        if not row.intersection(y):
            continue
        r = [Fraction(int(s in row)) for s in points]
        for h in range(len(r)):
            if not r[h]:
                continue
            if h not in pivots:
                pivots[h] = [a / r[h] for a in r]
                break
            r = [a - r[h] * b for a, b in zip(r, pivots[h])]
    return len(pivots)


def controls():
    first = edit(cyc(14, [0, 1, 4, 6]), [(0, 0), (7, 7)])
    dirs = range(121, 133)
    plane = [{(x * 11 + (slope * x + intercept) % 11) for x in range(11)} | {121 + slope}
             for slope, intercept in product(range(11), repeat=2)]
    plane += [set(range(11 * i, 11 * i + 11)) | {132} for i in range(11)]
    plane.append(set(dirs))
    require(all(len(a & b) == 1 for a, b in combinations(plane, 2)), "bad plane")
    # A1 and A2 are slope 0 and slope 1, C vertical, B the origin.
    second = edit(plane + [set()],
                  [(132, 121), (132, 122), (0, 0), (11, 0), (121, 132)],
                  [(133, z) for z in (121, 122, 0, 132)] +
                  [(j, 133) for j in (132, 0, 11, 121)])
    for board, k, x, y, rank, target, a, b in (
        (first, 4, {0, 7}, {0, 7}, 6, [3, 3], (0, 1, 1, 7), (7, 8, 8, 0)),
        (second, 12, {132, 133}, {0, 133}, 14, [4, 11],
         (133, 121, 0, 133), (132, 123, 22, 0)),
    ):
        cols = incidence(board, len(board))
        for side, chosen in ((board, x), (cols, y)):
            require(max(map(len, side)) <= k, "degree cap")
            require({i for i, r in enumerate(side) if len(r) < k} == chosen,
                    "wrong deficient sides")
        require(middle_rank(board, x, y) == rank, "middle rank")
        require(len(signatures(board)[2]) == (2 if k == 4 else 0), "addable positions")
        for ix, (i, s, j, z) in enumerate((a, b)):
            w = walks(board, cols, i)[z]
            require((s, j) in w and len(w) == target[ix], "wrong path")
        require(a[1] not in board[b[2]] and b[1] not in board[a[2]], "crossed walk")


def column_check(rows):
    """Independent saturation test using column intersections and a noncollinearity count."""
    cols = [{i for i, row in enumerate(rows) if z in row} for z in range(134)]
    require(all(len(x.intersection(y)) <= 1 for x, y in combinations(cols, 2)),
            "column collision")
    for z, col in enumerate(cols):
        connected = set.union(*(rows[j] for j in col))
        for i, row in enumerate(rows):
            if i not in col:
                require(not row.isdisjoint(connected), "column witness missing")
            if z < 3 and i < 3:
                require(sorted((s, j) for j in col for s in row.intersection(rows[j]))
                        == PATTERN[i][z], "column pattern")


def negative(raw):
    original = raw.splitlines()
    for row in (original[0] + " " + original[0].split()[-1], "nonnumeric", "1 2 3 4 5 134"):
        trial = "\n".join([row] + original[1:])
        try:
            read_board(trial)
        except ValueError:
            continue
        raise RuntimeError("malformed certificate accepted")
    try:
        incidence([{0, 1}, {0, 1}], 2)
    except ValueError:
        return
    raise RuntimeError("rectangle accepted")


def signed_parts(m):
    """Breadth-first augmenting paths for the signed cover of the two squares."""
    cap = (3**m + 2**m - 1) // 2**m
    slots = defaultdict(list)
    for w in sorted(product(range(3), repeat=m), key=lambda word: word.count(0)):
        # Search the alternating graph of compatible channels and assigned words.
        frontier = deque([w])
        via = {w: None}
        reached = set()
        goal = None
        while frontier and goal is None:
            current = frontier.popleft()
            choices = [(v,) if v else (1, 2) for v in current]
            for channel in product(*choices):
                if channel in reached:
                    continue
                reached.add(channel)
                if len(slots[channel]) < cap:
                    goal = channel
                    break
                for old in slots[channel]:
                    if old not in via:
                        via[old] = (current, channel)
                        frontier.append(old)
        require(goal is not None, "capacity matching failed")
        while True:
            slots[goal].append(current)
            if current == w:
                break
            old = current
            current, goal = via[current]
            slots[goal].remove(old)
    return {h: [((-1)**w.count(0), tuple(1 | (1 << v) for v in w),
                 tuple(1 | (1 << v) for v in w)) for w in block] for h, block in slots.items()}


def positive_parts(m):
    parts = {(): [(1, (), ())]}
    for _ in range(m):
        nxt = defaultdict(list)
        for prefix, block in parts.items():
            for ix, (_, x, y) in enumerate(block):
                h = 1 if ix < len(block) // 2 else 2
                g = 3 - h
                hmask, gmask = 1 | (1 << h), 1 | (1 << g)
                nxt[prefix + (h,)].append((1, x + (hmask,), y + (hmask,)))
                nxt[prefix + (g,)].append((1, x + (1 << g,), y + (gmask,)))
                nxt[prefix + (g,)].append((1, x + (1,), y + (1 << g,)))
        parts = nxt
    return parts


def check_words(labels, m):
    """Evaluate all valid words after building the left and right local maps separately."""
    # A zero right code discards two walks even if a left label is shared.
    left = {3: 1, 5: 1, 4: 2, 6: 2, 83: 3, 105: 4, 48: 0}
    right = {3: 1, 4: 2, 11: 3, 73: 4, 33: 0, 48: 0}
    capacities = []
    for create in (signed_parts, positive_parts):
        menus = [create(r) for r in range(m + 1)]
        cap = max(map(len, menus[-1].values()))
        capacities.append(cap)
        inputs = []
        for offset, codes in ((0, left), (2, right)):
            vectors = {}
            alphabet = sorted({w[offset:offset + 2] for w in labels})
            for key in product(alphabet, repeat=m):
                # Reverse each right pair to obtain (endpoint,internal).
                local = [p[::-1] if offset else p for p in key]
                if any(codes[t] == 0 for _, t in local):
                    vectors[key] = ()
                    continue
                active = [(z, codes[t]) for z, t in local if codes[t] in (1, 2)]
                pieces = menus[len(active)][tuple(h for _, h in active)]
                require(len(pieces) <= cap, "inconsistent slot bound")
                weight = []
                for sign, xs, ys in pieces:
                    masks = ys if offset else xs
                    kept = all((1 << z) & mask for (z, _), mask in zip(active, masks))
                    weight.append((1 if offset else sign) if kept else 0)
                vectors[key] = tuple(weight)
            inputs.append(vectors)
        totals = Counter()
        for word in product(labels, repeat=m):
            u = inputs[0][tuple(e[:2] for e in word)]
            v = inputs[1][tuple(e[2:] for e in word)]
            weight = sum(a * b for a, b in zip(u, v))
            if create is positive_parts:
                require(weight in (0, 1), "wrong representative weight")
            totals[tuple(3 * i + z for i, s, j, z in word)] += weight
        require(len(totals) == 9**m and set(totals.values()) == {1}, "walk sum")
    return capacities


def triangular(m):
    counts = []
    for letters in ("C", "A", "L", "AC", "CL", "AL", "ACL"):
        keep = [w for w in product(letters, repeat=m) if
                max([j for j, u in enumerate(w) if u == "A"], default=-1) <
                min([j for j, u in enumerate(w) if u == "L"], default=m)]
        keep.sort(key=lambda w: (-("".join(w).rfind("A")), w))
        for j, w in enumerate(keep):
            for earlier in keep[:j]:
                require(("A", "L") not in zip(w, earlier), "invalid local walk")
                require(any(a > b for a, b in zip(w, earlier)), "missing marked coordinate")
        counts.append(len(keep))
    require(counts == [1, 1, 1, 2**m, 2**m, m + 1, (m + 2) * 2**(m - 1)], "triangle size")
    return counts[-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("test", "verify", "reproduce"))
    mode = parser.parse_args().mode
    raw = (Path(__file__).resolve().parents[2] / "certificates/Alg/board134.txt").read_text("ascii")
    negative(raw)
    rows = read_board(raw)
    labels = check_witness(rows)
    column_check(rows)
    controls()
    central()
    smith()
    print("Central assignments 0/4 1/3 2/2. Smith pairs -6 1104. Board 134 x 134, 1129 marks.")
    print("Middle ranks 6 and 14. Plane modification walk counts 4 and 11.")
    print("Malformed rows and a rectangle rejected. Saturation and all 12 local walks verified.")
    sizes = [triangular(m) for m in range(1, 7)]
    print("Three-letter triangular sizes", *sizes)
    upto = 22 if mode == "reproduce" else 8
    counts = [gadget(a, b, k - 1 - a - b) for k in range(8, upto + 1)
              for a in range(1, k - 1) for b in range(1, k - a)]
    totals = tuple(map(sum, zip(*counts)))
    if mode == "reproduce":
        require(totals == (1505, 199720, 382608), "sparse totals")
    print("Local examples, pairs, walks", *totals)
    for m, expected in enumerate(([2, 2], [3, 3], [4, 5], [6, 8], [8, 12]), 1):
        if m > 2 and mode != "reproduce":
            break
        cap = check_words(labels, m)
        require(cap == expected, "capacity mismatch")
        print("Length, walks, signed slots, representative slots", m, 12**m, *cap)


if __name__ == "__main__":
    main()
