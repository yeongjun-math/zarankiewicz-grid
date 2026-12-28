"""List completions of near-plane boards and run optional consistency checks.

The mathematical claims in the distance section have counting proofs.
This implementation tests those proofs on examples without supplying any
necessary premise. Input and output use zero-based column indices by row.
"""

from argparse import ArgumentParser
from itertools import combinations, permutations, product
import json
from math import comb, isqrt, factorial
from sys import stdin
from random import Random


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def transpose(rows):
    result = [set() for _ in rows]
    for i, row in enumerate(rows):
        for p in row:
            result[p].add(i)
    return result


def conflict(rows):
    """Return one rectangle as an ordered tuple of four pairs, if present."""
    seen = {}
    for i, row in enumerate(rows):
        for p, q in combinations(sorted(row), 2):
            if (p, q) in seen:
                j = seen[p, q]
                return ((j, p), (j, q), (i, p), (i, q))
            seen[p, q] = i
    return ()


def parse(k, raw):
    if type(k) is not int or k < 4:
        raise ValueError("Expected an integer k of at least four")
    if not isinstance(raw, (tuple, list)) or len(raw) - k * (k - 1) not in (1, 2):
        raise ValueError("Incorrect number of rows")
    for row in raw:
        if not isinstance(row, (tuple, list, set, frozenset)):
            raise ValueError("Each row must list its marked columns")
        if any(type(p) is not int or p < 0 or p >= len(raw) for p in row):
            raise ValueError("Only zero-based integer columns are allowed")
        if len(set(row)) != len(row):
            raise ValueError("Duplicate incidence")
    return tuple(frozenset(row) for row in raw)


def max_matching(graph):
    """Augment from all exposed left vertices until no path remains."""
    forward, reverse = {}, {}
    while True:
        queue = [x for x in graph if x not in forward]
        explored = set(queue)
        pred = {}
        target = None
        for x in queue:
            for y in graph[x]:
                if y in pred:
                    continue
                pred[y] = x
                if y not in reverse:
                    target = y
                    break
                if reverse[y] not in explored:
                    explored.add(reverse[y])
                    queue.append(reverse[y])
            if target is not None:
                break
        if target is None:
            return len(forward)
        y = target
        while y is not None:
            x = pred[y]
            previous = forward.get(x)
            forward[x], reverse[y] = y, x
            y = previous


def restrictions(initial, input_rows, depth):
    """Partition the search by the first false corner of each rectangle."""
    # The set of required cells is persistent for each branch.
    required = {(i, p) for i, row in enumerate(input_rows) for p in row}
    stack = [(initial, required, depth)]
    while stack:
        trial, fixed, remaining = stack.pop()
        rectangle = conflict(trial)
        if not rectangle:
            yield trial
        elif remaining:
            for position in rectangle:
                if position in fixed:
                    continue
                i, p = position
                new = list(trial)
                new[i] = trial[i] - {p}
                stack.append((new, fixed, remaining - 1))
                fixed = fixed | {position}


def groups(restricted, visible, number, k):
    """Recover the sets of visible neighbours of hidden vertices."""
    singles = {p for p in visible if len(restricted[p]) == k - 1}
    avoid = {p: {q for q in singles if p != q and
                 restricted[p].isdisjoint(restricted[q])} for p in singles}
    recovered = []
    while singles:
        p = min(singles)
        family = {p} | {q for q in avoid[p] if avoid[p] & avoid[q]}
        if len(family) < 3 or not family <= singles:
            return None
        singles -= family
        members = family | {q for q in visible - family
                            if sum(restricted[q].isdisjoint(restricted[z])
                                   for z in family) >= 2}
        recovered.append(members)
    if len(recovered) != number:
        return None
    return recovered


def assemble(core, known, k, hidden_rows, hidden_cols, I, J):
    row_patterns = groups(transpose(core), J, len(hidden_rows), k)
    col_patterns = groups(core, I, len(hidden_cols), k)
    if row_patterns is None or col_patterns is None:
        return
    # Fill a hidden corner precisely when its length-three test is empty.
    corner = {(u, v) for u, R in enumerate(row_patterns)
              for v, C in enumerate(col_patterns)
              if not any(core[i] & R for i in C)}
    for row_labels in permutations(hidden_rows):
        for col_labels in permutations(hidden_cols):
            out = [set(row) for row in core]
            for u, i in enumerate(row_labels):
                out[i].update(row_patterns[u])
            for v, p in enumerate(col_labels):
                for i in col_patterns[v]:
                    out[i].add(p)
            for u, v in corner:
                out[row_labels[u]].add(col_labels[v])
            if any(len(row) != k or not old <= row for row, old in zip(out, known)):
                continue
            if any(len(col) != k for col in transpose(out)) or conflict(out):
                continue
            yield tuple(map(frozenset, out))


def complete(raw, k, mode="auto"):
    """Yield each solution once. A failed sufficient test raises an exception."""
    A = parse(k, raw)
    AT = transpose(A)
    if conflict(A) or any(len(x) > k for axis in (A, AT) for x in axis):
        return
    labels = set(range(len(A)))
    h = k * len(A) - sum(map(len, A))

    def hidden(r):
        X = tuple(i for i in range(len(A)) if len(A[i]) <= k-r)
        Y = tuple(p for p in range(len(A)) if len(AT[p]) <= k-r)
        return X, Y

    # The simultaneous test uses the full budget without optional discounts.
    options = []
    if mode in ("simultaneous", "auto"):
        for r in range(1, (k+1)//2 + 1):
            X, Y = hidden(r)
            m = len(X) + len(Y)
            for j in range(1, k-m):
                if h < j * (k + 1 - 2*r) - comb(j, 2):
                    options.append((m, j, X, Y))
                    break
    if options:
        _, target, X, Y = min(options)
    elif mode in ("branch", "auto"):
        X, Y = hidden((k+3)//4)
        if len(X) + len(Y) > k - 2:
            raise NotImplementedError("Too many hidden axes for the branching rule")
        target = 0
    else:
        raise NotImplementedError("No supported simultaneous threshold")
    I, J = labels.difference(X), labels.difference(Y)
    Q = [set() for _ in A]
    for i in I:
        # Test against the original board, including both hidden parts.
        forbidden = set()
        for z in A[i]:
            for y in AT[z] - {i}:
                forbidden.update(A[y])
        Q[i] = (J - forbidden) | (A[i] & J)
    if target:
        QT = transpose(Q)
        core = [set(row) for row in Q]
        for i in I:
            for p in Q[i] - A[i]:
                graph = {y: Q[y] & (Q[i]-{p}) for y in QT[p]-{i}}
                if max_matching(graph) >= target:
                    core[i].remove(p)
        cells = [core] if not conflict(core) else []
    else:
        cells = restrictions(Q, A, comb(h, 2) // comb(k//2, 2))
    for core in cells:
        yield from assemble(core, A, k, X, Y, I, J)


def prime_plane(p):
    # Prime inputs 7 and 11 only. The last point labels the vertical direction.
    n = p*p
    rows = [{x*p + (m*x+c) % p for x in range(p)} | {n+m}
            for m in range(p) for c in range(p)]
    rows += [{i*p + y for y in range(p)} | {n+p} for i in range(p)]
    rows.append(set(range(n, n+p+1)))
    return tuple(map(frozenset, rows))


def basic():
    small = tuple(frozenset((i+j) % 14 for j in (0, 1, 4, 6)) for i in range(14))
    for mode in ("simultaneous", "branch"):
        check(list(complete(small, 4, mode)) == [small], "cyclic board")
    for bad in ([[]], [[0, 0]] + [[]]*13, [[False]] + [[]]*13,
                [[14]] + [[]]*13, [[-1]] + [[]]*13):
        try:
            list(complete(bad, 4))
        except ValueError:
            continue
        raise RuntimeError("Invalid input accepted")
    check(not list(complete([[0, 1]]*2 + [[]]*12, 4)), "rectangle")
    check(not list(complete([list(range(5))] + [[]]*13, 4)), "degree")
    try:
        list(complete([[]]*14, 4))
    except NotImplementedError:
        pass
    else:
        raise RuntimeError("An unsupported board needs an inconclusive result")
    for edges in product((0, 1), repeat=9):
        graph = {i: {j for j in range(3) if edges[3*i+j]} for i in range(3)}
        oracle = max(sum(p[i] in graph[i] for i in range(3))
                     for p in permutations(range(3)))
        check(max_matching(graph) == oracle, "matching")
    print("Cyclic board, malformed rows, invalid boards, unsupported size, 512 matchings passed")


def labelled(p):
    B = prime_plane(p)
    k = p+1
    check(not conflict(B) and all(len(row) == k for row in B), "plane")
    sizes = []
    for count in (2, 3, 4):
        example = [{p*p}] * count + list(B[count:])
        expected = {tuple(perm) + B[count:] for perm in permutations(B[:count])}
        for mode in ("branch", "auto"):
            answers = list(complete(example, k, mode))
            check(len(answers) == factorial(count) and set(answers) == expected,
                  "labelled counts")
        sizes.append(len(expected))
    a, b = min(B[0]-B[1]), min(B[1]-B[0])
    mixed = tuple(frozenset(b if x == a else a if x == b else x for x in row)
                  for row in (B[1], B[0]) + B[2:])
    common = [r & s for r, s in zip(B, mixed)]
    check(sum(k-len(row) for row in common) == 4*k-8, "mixed cost")
    answers = list(complete(common, k, "branch"))
    check(len(answers) == 2 and set(answers) == {B, mixed}, "mixed list")

    # A false individually admissible candidate survives until path testing.
    point = 1
    cuts = [(i, next(iter(row & B[0]))) for i, row in enumerate(B) if point in row]
    M = [set(row) for row in B]
    for i, x in cuts:
        M[i].remove(x)
    check(not conflict([M[0] | {point}] + M[1:]), "false candidate")
    for mode in ("simultaneous", "branch"):
        check(list(complete(M, k, mode)) == [B], "middle deletions")
    print(f"Order {p} labelled lists {sizes}, mixed gap {4*k-8}, middle deletions passed")


def oracle():
    # Fill deficient rows directly, with no threshold, matching, or lift.
    def solve(M, k):
        cols = list(map(len, transpose(M)))
        def step(i):
            while i < len(M) and len(M[i]) == k:
                i += 1
            if i == len(M):
                if min(cols) == max(cols) == k:
                    yield tuple(map(frozenset, M))
                return
            holes = [p for p in range(len(M)) if cols[p] < k and p not in M[i]]
            for fill in combinations(holes, k-len(M[i])):
                revised = M[i] | set(fill)
                if any(len(revised & row) > 1 for j, row in enumerate(M) if j != i):
                    continue
                M[i] = revised
                for p in fill:
                    cols[p] += 1
                yield from step(i+1)
                M[i] -= set(fill)
                for p in fill:
                    cols[p] -= 1
        return set(step(0))

    rng = Random(481)
    B = prime_plane(7)
    marks = [(i, j) for i, row in enumerate(B) for j in sorted(row)]
    for _ in range(24):
        C = [set(row) for row in B]
        for i, j in rng.sample(marks, 5):
            C[i].remove(j)
        expected = solve([set(row) for row in C], 8)
        for mode in ("branch", "simultaneous"):
            answers = list(complete(C, 8, mode))
            check(len(answers) == len(expected) and set(answers) == expected,
                  "direct filling comparison")
    print("Both procedures agree with direct filling on 24 samples")


def arithmetic():
    for k in range(8, 2001):
        h = (3*k*(k-1)-1)//32
        for r, j, limit in [((k+3)//4, k//4, h)] + (
                [((2*k+8)//9, k//3, (k*(k-1)-1)//8)] if k >= 120 else []):
            check(j*(k+1-2*r) - comb(j, 2) > limit, "threshold")
            if j == k//4:
                check(2*limit < r*(k-j), "hidden count")
            else:
                s = k-j
                gap = s*(r-1)-limit
                check(gap > 0 and 8*gap*gap > s**3, "large hidden count")
        if k <= 180:
            if k >= 120:
                h = (k*(k-1)-1)//8
            for total in range(k-1):
                if total*(k-1) - total**2//2 > h:
                    break
                for v in range(total//2 + 1):
                    u = total-v
                    cap = min(u*v, u+isqrt(v*v*u))
                    low = max(0, total*(k-1)-2*cap)
                    if low <= h:
                        check(factorial(u)*factorial(v) <= factorial(low//(k-1)),
                              "factorial bound")
    for k, expected in ((12,23),(18,41),(32,83),(64,640),(100,1687),
                        (125,2839),(216,12007),(512,87058)):
        j = 4 if k < 64 else 1 + max(i for i in range(k)
                                     if 5*i <= k or (2*k >= 3*i and
                                                     (2*k-3*i)**2 >= 225*k))
        # M is the largest integer with M(M+j)<=j^2(j-1).
        M = max(i for i in range(j*isqrt(j)+j+1) if i*(i+j) <= j*j*(j-1))
        bound = j*(k-1)-comb(j, 2)-M-(k-2)
        check(bound == expected, "optimised gap")
    print("Recovery inequalities through k=2000, factorial bound through k=180, eight gaps passed")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("test", "verify", "reproduce", "list"))
    cli.add_argument("--k", type=int)
    cli.add_argument("--mode", choices=("auto", "branch", "simultaneous"), default="auto")
    opts = cli.parse_args()
    if opts.action == "list":
        if opts.k is None:
            cli.error("--k is required for list")
        for solution in complete(json.load(stdin), opts.k, opts.mode):
            print(json.dumps([sorted(row) for row in solution]))
        return
    basic()
    if opts.action != "test":
        labelled(7)
        arithmetic()
    if opts.action == "reproduce":
        labelled(11)
        oracle()


if __name__ == "__main__":
    main()
