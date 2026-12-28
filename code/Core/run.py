"""Labelled examples. No enumerations are needed by the general theorem."""
from itertools import product
import sys


def require(flag, error="invariant failed"):
    if not flag:
        raise ValueError(error)


def geometry(q):
    """Normalize homogeneous coordinates at the first nonzero entry."""
    require(type(q) is int and q >= 2 and all(q % d for d in range(2, q)))
    keys = [(1, a, b) for a, b in product(range(q), repeat=2)]
    keys += [(0, 1, b) for b in range(q)] + [(0, 0, 1)]
    return [{j for j, (x, y, z) in enumerate(keys)
             if (a*x + b*y + c*z) % q == 0} for a, b, c in keys]


def inspect(rows, paths=True):
    """Check raw rows before converting them to bit masks."""
    n = len(rows)
    pencils = [0]*n
    for i, row in enumerate(rows):
        x = used = 0
        for p in row:
            require(type(p) is int and 0 <= p < n, "invalid point")
            bit = 1 << p
            require(not x & bit, "duplicate point")
            require(not used & pencils[p], "rectangle")
            used |= pencils[p]
            pencils[p] |= 1 << i
            x |= bit
    free = set()
    if paths:
        for i, row in enumerate(rows):
            through = 0
            for p in row:
                through |= pencils[p]
            for p, pencil in enumerate(pencils):
                if not pencil & through:
                    free.add((i, p))
    return list(map(len, rows)), [m.bit_count() for m in pencils], free

def decision(q, rows):
    require(type(q) is int and q >= 7 and len(rows) == q*q+q+2)
    a, b, _ = inspect(rows, False)
    k = q+1
    require(sum(a) >= k*(len(rows)-1)+3, "outside the criterion")
    return max(a+b) <= k and sum(x < k for x in a)*sum(x < k for x in b) >= k*len(rows)-sum(a)


def modification(plane, size):
    rows = [set(line) for line in plane]
    new = len(rows)
    r, *other = sorted(plane[0])
    keep = set(other[:size])
    # The point with index zero lies off the first line.
    rows[0] = {r, new} | (set(other)-keep)
    for j, line in enumerate(plane):
        if 0 in line:
            if r in line:
                rows[j] = (line-{r}) | {new}
            elif keep & line:
                rows[j] = (line-{0}) | {new}
    rows.append({r, 0} | keep)
    return rows


def margin():
    rows = modification(geometry(7), 3)
    a, b, free = inspect(rows)
    require(not free and sum(a) == 459 and not decision(7, rows))
    cells = [(i, p) for i, row in enumerate(rows) for p in row if a[i] == b[p] == 8]
    require(len(cells) == 439)
    for i, p in cells:
        trial = rows.copy()
        trial[i] = rows[i] - {p}
        x, y, holes = inspect(trial)
        require(sorted(x) == sorted(y) == [5, 6, 7]+[8]*55)
        require(holes == {(i, p)} and sum(x) == 458)
    print("439 full-endpoint deletions, each with exactly one insertion")

def splits():
    plane = geometry(7)
    label = sorted(plane[0])
    lines = [line for line in plane[1:] if 0 not in line]
    core = [line-plane[0] for line in lines]
    xs = [{i for i, line in enumerate(lines) if p in line} for p in label]
    ys = [next(line for line in plane if 0 in line and p in line)-{p, 0}
          for p in label]

    def check(pairs):
        board = [set(line) for line in core]
        pts = label+[57]
        for p, (left, right) in zip(pts, pairs, strict=True):
            for i in left:
                board[i].add(p)
            board.append(right | {p, 0})
        board.append(set(pts))
        a, b, _ = inspect(board, False)
        require(sum(a) == 459 and max(a) == max(b) == 9)
        require(a.count(9) == b.count(9) == 1)

    pairs = list(zip(xs, ys))
    fixed = sorted(xs[0])
    for bits in product(range(2), repeat=12):
        u = {i for i, b in zip(fixed, bits[:6]) if b}
        v = {i for i, b in zip(sorted(ys[0]), bits[6:]) if b}
        check([(u, v), (xs[0]-u, ys[0]-v)] + pairs[1:])
    count = 0
    for states in product(range(3), repeat=6):
        u = {i for i, b in zip(fixed, states) if b == 1}
        v = {p for i, b in zip(fixed, states) if b == 2 for p in core[i] & ys[1]}
        if u and v:
            check([(xs[0]-u, ys[0]), (xs[1], ys[1]-v), (u, v)] + pairs[2:])
            count += 1
    require(count == 602)
    print("4096 same-index and 602 distinct-index splits at order seven")

def main(mode):
    require(mode in ("test", "verify", "reproduce"))
    x, y, free = inspect(geometry(2))
    require(x == y == [3]*7 and not free)
    for bad in ([[True]], [[0, 0]], [[-1]], [[1]], [[0, 1], [0, 1]]):
        try:
            inspect(bad)
        except ValueError:
            continue
        raise RuntimeError("invalid input accepted")
    try:
        decision(7, [[] for _ in range(58)])
    except ValueError:
        pass
    else:
        raise RuntimeError("applied outside the range")
    print("Fano incidence and six negative tests passed")
    if mode != "test":
        margin()
    if mode == "reproduce":
        count = 0
        for q in (7, 11, 13, 17):
            plane = geometry(q)
            for a in range(1, q):
                rows = modification(plane, a)
                x, y, holes = inspect(rows)
                expected = sorted([q-a-1, a-1]+[0]*(len(plane)-1))
                require(sorted(q+1-i for i in x) == sorted(q+1-i for i in y) == expected)
                require(not holes and not decision(q, rows))
                count += 1
        require(count == 44)
        print("44 bounded modifications at orders 7, 11, 13 and 17")
        splits()


if __name__ == "__main__":
    main(sys.argv[1])
