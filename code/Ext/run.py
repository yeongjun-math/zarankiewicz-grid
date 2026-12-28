"""Supplementary checks of the labelled counts for a single order-seven core."""
from functools import lru_cache
from itertools import product
import json
from math import comb, isqrt
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bit_positions(bits):
    while bits:
        last = bits & -bits
        yield last.bit_length() - 1
        bits -= last


def subsets(bits):
    """Iterate over all submasks, including both endpoints."""
    part = bits
    while True:
        yield part
        if not part:
            break
        part = (part - 1) & bits


def table_check():
    exact = [(7, 58, 459), (9, 92, 913), (11, 134, 1599), (13, 184, 2565),
             (16, 274, 4644), (19, 382, 7623), (23, 554, 13275),
             (25, 652, 16929), (27, 758, 21199), (29, 872, 26133),
             (31, 994, 31779), (32, 1058, 34884), (73, 5404, 399825),
             (79, 6322, 505683), (128, 16514, 2130180)]
    upper = [(14, 212, 3167), (21, 464, 10188), (22, 508, 11663),
             (30, 932, 28863), (33, 1124, 38184), (77, 6008, 468548)]
    for q, n, value in exact + upper:
        require(n == q**2 + q + 2, "side length")
        k = q + 1
        square = k**(2+n//2) * (k-2)**(n//2-1)
        require(isqrt(square)**2 < square, "determinant")
        if (q, n, value) in exact:
            p = next(t for t in range(2, q+1) if q % t == 0)
            a = q
            while a % p == 0:
                a //= p
            require(a == 1 and value == k * (n-1) + 3, "prime power row")
        else:
            require(q % 4 in (1, 2) and value == k * (n-1) + 2, "upper row")
            for t in range(1+isqrt(q)):
                require(isqrt(q-t*t)**2 != q-t*t, "two squares")
    return len(exact) + len(upper)


class Core:
    """Both sides are nonzero vectors. Incidence means dot product one."""
    def __init__(self, q):
        require(type(q) is int and q >= 3 and
                all(q % j for j in range(2, isqrt(q)+1)), "prime order")
        vectors = list(product(range(q), repeat=2))[1:]
        self.q = q
        self.size = len(vectors)
        self.all = (1 << self.size) - 1

        def mask(test):
            return sum(1 << j for j, v in enumerate(vectors) if test(*v))

        self.rows = [mask(lambda x, y: (a*x + b*y) % q == 1) for a, b in vectors]
        self.groups = [(mask(lambda x, y: (a*y - b*x) % q == 0),
                        mask(lambda x, y: (a*x + b*y) % q == 0))
                       for a, b in [(1, b) for b in range(q)] + [(0, 1)]]
        for i, row in enumerate(self.rows):
            require(row.bit_count() == q, "core degree")
            for other in self.rows[:i]:
                require((row & other).bit_count() <= 1, "core rectangle")
        for side in zip(*self.groups):
            require(all(g.bit_count() == q-1 for g in side), "group size")
            require(sum(side) == self.all, "partition")

    @lru_cache(None)
    def neighbors(self, subset):
        result = 0
        for i in bit_positions(subset):
            result |= self.rows[i]
        return result

    @lru_cache(None)
    def local(self, b, a):
        require(not (self.neighbors(b) & a), "incompatible pieces")
        # A second path through a core row or a core point rules a blank out.
        cols = self.all & ~(a | self.neighbors(b | self.neighbors(a)))
        rows = self.all & ~(b | self.neighbors(a | self.neighbors(b)))
        conflicts = sum((self.rows[i] & cols).bit_count() for i in bit_positions(rows))
        return cols.bit_count(), rows.bit_count(), conflicts

    def literal(self, slots):
        """Rebuild a full board and count three-paths without class formulas."""
        s, k = self.size, self.q+1
        require(len(slots) == k+1, "number of pairs")
        board = self.rows.copy()
        long_point = 1 << s
        for h, (b, a) in enumerate(slots):
            new = 1 << (s+1+h)
            for i in bit_positions(b):
                board[i] |= new
            board.append(a | new | long_point)
        board.append(((1 << (k+1)) - 1) << (s+1))
        n = len(board)
        require(sum(row.bit_count() for row in board) == k*(n-1)+3, "marks")
        singles = []
        for i, row in enumerate(board):
            times = [0] * n
            for j, other in enumerate(board):
                if i != j:
                    common = row & other
                    require(common.bit_count() <= 1, "rectangle")
                    if common:
                        for c in bit_positions(other & ~row):
                            times[c] += 1
            for c, number in enumerate(times):
                if number == 1:
                    singles.append((i, c))
        paired = 0
        for pos, (i, c) in enumerate(singles):
            for j, d in singles[:pos]:
                board[i] |= 1 << c
                board[j] |= 1 << d
                total = sum(comb((x & y).bit_count(), 2) for m, x in enumerate(board)
                            for y in board[:m])
                paired += (total == 2)
                board[i] ^= 1 << c
                board[j] ^= 1 << d
        return len(singles), paired

    def weight(self, slots):
        c = b = w = 0
        for pair in slots:
            x, y, z = self.local(*pair)
            c, b, w = c+x, b+y, w+z
        return c+b, c*b-w

    def splits(self):
        yield 0, self.groups + [(0, 0)]
        for i, (x, y) in enumerate(self.groups):
            rest = [g for h, g in enumerate(self.groups) if h != i]
            anchor = x & -x
            for other, a in product(subsets(x ^ anchor), subsets(y)):
                b = other | anchor
                if b != x or a != y:
                    yield 0, rest + [(b, a), (x ^ b, y ^ a)]
            for j, (w, z) in enumerate(self.groups):
                if j == i:
                    continue
                keep = [g for h, g in enumerate(self.groups) if h not in (i, j)]
                for u in subsets(x):
                    if u:
                        for v in subsets(z & ~self.neighbors(u)):
                            if v:
                                yield 1, keep + [(u, v), (x ^ u, y), (w, z ^ v)]

    def enumerate(self):
        family = [0, 0]
        first = second = 0
        for kind, slots in self.splits():
            family[kind] += 1
            a, b = self.weight(slots)
            first += a
            second += b
        return dict(q=self.q, one_direction_including_empty=family[0],
                    two_directions=family[1], all_splits=sum(family),
                    single_insertions=first, paired_insertions=second)


def formula(q):
    k, r = q+1, q-1
    one = 1 + k*(2**(2*r-1)-1)
    two = k*q*(3**r-2**(r+1)+1)
    return dict(q=q, one_direction_including_empty=one, two_directions=two,
                all_splits=one+two,
                single_insertions=k*r*(4**r+4*q*(3**(r-1)-2**(r-1))),
                paired_insertions=k*r*r*(4**r//2)+4*k*q*r*(r-1)*3**(r-2))


def unique_fields(pairs):
    value = dict(pairs)
    require(len(value) == len(pairs), "duplicate field")
    return value


def verify(data):
    require(type(data) is dict and all(type(x) is int for x in data.values())
            and data == formula(7), "incorrect certificate")


def negative(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError("corrupt input accepted")


def main(action):
    require(action in ("test", "verify", "reproduce"), "unknown action")
    path = Path(__file__).resolve().parents[2] / "certificates/Ext/counts.json"
    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_fields)
    if action == "test":
        c = Core(3)
        negative(lambda: unique_fields([("q", 7), ("q", 7)]))
        negative(lambda: Core(4))
        negative(lambda: c.local(1, c.rows[0]))
        negative(lambda: verify({**data, "all_splits": 0}))
        for _, slots in c.splits():
            require(c.literal(slots) == c.weight(slots), "small board path count")
        require(c.enumerate() == formula(3), "small core")
        print("Order-three local checks and four rejection tests passed")
    else:
        verify(data)
        print("Arithmetic table checks:", table_check())
        if action == "reproduce":
            direct = Core(7).enumerate()
            require(direct == data, "split totals disagree")
            print("Enumerated", json.dumps(direct, sort_keys=True))
        else:
            print("Closed formulas agree with the order-seven certificate")


if __name__ == "__main__":
    main(sys.argv[1])
