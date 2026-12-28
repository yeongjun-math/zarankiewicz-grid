"""Construct all test inputs algebraically. No external database is read."""
from itertools import combinations, permutations, product

alphabet = range(12)
pairs = tuple(combinations(range(6), 2))


def check(ok, message):
    if not ok:
        raise ValueError(message)


def plus(a, b):
    return (a % 4 ^ b % 4) + 4 * ((a // 4 + b // 4) % 3)


def minus(a, b):
    return (a % 4 ^ b % 4) + 4 * ((a // 4 - b // 4) % 3)


def rotate(word):
    """Order-three action on normalized words in (C2^2 x C3)^6."""
    def linear(a):
        return (0, 3, 1, 2)[a % 4] + 4 * (a // 4)
    return tuple(plus(linear(minus(word[k], word[2])), b)
                 for k, b in zip((2, 1, 4, 3, 0, 5), (0, 2, 4, 11, 8, 5)))


def cycle(w):
    return w, rotate(w), rotate(rotate(w))


def slots(w):
    return sum(1 << (12*i + minus(w[j], w[k]))
               for i, (j, k) in enumerate(pairs))


def pack(w):
    state = 0
    for t in cycle(w):
        flags = slots(t)
        if flags & state:
            return 0
        state |= flags
    return state


def offsets():
    """Recover the difference matrix by orbit packing with two anchor values."""
    start = (0,) * 6
    taken = pack(start)
    options = [sorted(set(alphabet) - {w[i] for w in cycle(start)}) for i in range(1, 6)]
    pool = []
    for coords in product(*options):
        w = (0,) + coords
        if w != min(cycle(w)) or slots(w) & taken:
            continue
        m = pack(w)
        if m and not m & taken:
            pool.append((w, m))
    check(len(pool) == 198, "orbit population")
    solutions = []
    for (a,x), (b,y), (c,z) in combinations(pool, 3):
        if a[1:3] == (1,6) and not (x & y or y & z or x & z):
            solutions.append([start, a, b, c])
    check(len(solutions) == 1, "ambiguous anchors")
    words = [w for seed in solutions[0] for w in cycle(seed)]
    for j, k in pairs:
        check({minus(w[j], w[k]) for w in words} == set(alphabet), "incomplete difference")
    # Fix row labels so that the first square in column zero has offset (u,-t).
    return sorted(words, key=lambda w: minus(w[1] % 4, 4 * (w[1] // 4)))


def nets():
    words = offsets()
    points = [(r,) + tuple(plus(x, y) for y in w)
              for r, w in enumerate(words) for x in alphabet]
    for i, j in combinations(range(7), 2):
        check(len({(p[i], p[j]) for p in points}) == 144, "nonorthogonal coordinates")
    for j, k in pairs:
        for r, *v in points:
            check(plus(v[j], minus(words[r][k], words[r][j])) == v[k],
                  "nonadditive row triple")
    result = {}
    for i, j, k in combinations(range(1, 7), 3):
        table = [-1] * 144
        for p in points:
            table[12*p[i] + p[j]] = p[k]
        result[f"{i}{j}{k}"] = table
    return result


def groups():
    even = [p for p in permutations(range(4))
            if sum(p[i] > p[j] for i, j in combinations(range(4), 2)) % 2 == 0]
    return {"A4": [even.index(tuple(x[t] for t in y)) for x in even for y in even],
            "D12": [(x % 6 + (1 if x < 6 else -1) * y) % 6 + 6*((x // 6) ^ (y // 6))
                    for x in alphabet for y in alphabet]}
