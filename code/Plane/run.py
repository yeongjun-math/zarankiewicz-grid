"""Exhaust the necessary numerical records for 134 lines in order 12."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt, prod
from pathlib import Path
import hashlib
import json
import sys


def require(ok, context):
    if not ok:
        raise ValueError(context)


def rational_root(x):
    """The nonnegative square root, or None if not rational."""
    if x < 0:
        return None
    k = isqrt(x.numerator * x.denominator)
    y = F(k, x.denominator)
    return y if y * y == x else None


def multisets(remaining, largest):
    """Deficits at least 3 with prescribed sum of f(f-2), descending."""
    if remaining == 0:
        yield ()
    elif largest >= 3:
        weight = largest * (largest - 2)
        for n in range(remaining // weight + 1):
            for tail in multisets(remaining - n * weight, largest - 1):
                yield (largest,) * n + tail


def bounds(t):
    for T in multisets(t * (t - 14), t - 12):
        m, odd = divmod(13 * t - sum(T), 2)
        if m < 1 or odd:
            continue
        if t % 2 and sum(13 - f for f in T if f % 2) < 157 - t:
            continue
        extra = sum(T) - 3 * len(T)
        upper = (54 - 2*t) * m
        for f in T:
            lower = f * (24 - t + f)
            if lower > m:
                break
            upper += (f - 3) * min(m, 12*f, lower + extra - f + 3)
        else:
            yield T, m, upper


def Q(m, a):
    k, r = divmod(m, a)
    return a*k*k + (2*k + 1)*r


@cache
def profile(shape, t):
    p = tuple(a+b for a, b in shape)
    tau = tuple(F(4*a*b, a+b) for a, b in shape)
    return p, tau, t - sum(p) + len(p), t - sum(tau)


def patterns(t):
    """Labels are sorted on (total vertices, smaller side)."""
    sigma = 54 - 2*t
    sizes = [(a, p-a) for p in range(sigma, t+2) for a in range(1, p//2 + 1)]
    for c in range(1, t//(sigma-1) + 1):
        for shape in combinations_with_replacement(sizes, c):
            if sum(a+b-1 for a, b in shape) > t:
                continue
            p, _, r, R = profile(shape, t)
            if R < 0 or (r == 0 and (R or rational_root(prod(p)) is None)):
                continue
            if r == 1 and R and rational_root(prod(p)*R) is None:
                continue
            yield shape


@cache
def edge_range(t, a, b):
    sigma = 54 - 2*t
    lo = max(a+b-1, a*(sigma-a), b*(sigma-b))
    out = []
    for m in range(lo, a*b+1):
        C = Q(m, a) + Q(m, b)
        if t*(C - 12*m) <= 4*m*m:
            out.append((m, C))
    return out


def records(t):
    split = defaultdict(list)
    for T, m, upper in bounds(t):
        split[m].append((T, upper))
    for shape in patterns(t):
        for pack in product(*(edge_range(t, *side) for side in shape)):
            edges = tuple(m for m, _ in pack)
            if sum(edges) not in split:
                continue
            if any(l == r and i > j for l, r, i, j in
                   zip(shape, shape[1:], edges, edges[1:])):
                continue
            if any((Ci-12*i)*j*j + (Cj-12*j)*i*i > 0
                   for (i, Ci), (j, Cj) in combinations(pack, 2)):
                continue
            low = sum(C for m, C in pack)
            for T, upper in split[sum(edges)]:
                if low <= upper:
                    yield (shape, edges, T)


def connected(t, side, m, T):
    """Check every branch-specific premise needed by the connected proof."""
    a, b = side
    p = a+b
    n, h, g = map(T.count, (3, 4, 5))
    if t == 18:
        return (side, m, T) == ((9, 9), 81, (3,)*24)
    if t == 19:
        return side == (9, 10)
    if t == 20:
        return (p == t and 8 <= a <= 10 and
                (a != b or n or (m == 100 and h == len(T) == 15)))
    if t == 21:
        return ((p == t and 8 <= a <= 10) or
                side == (10, 10) or (side == (9, 11) and n >= 15))
    if t == 22:
        if p == 20:
            return ((side in [(9, 11), (10, 10)] and m == 99 and
                     h == len(T) == 22) or
                    (side == (10, 10) and m == 98 and
                     (n, h, g, len(T)) == (3, 19, 1, 23)))
        if side in [(11, 11), (10, 11)]:
            return n + g > 0 or 4*h > 121-m
        if side == (9, 12):
            return n > 0 or (h >= 12 and m >= 99)
        return p == t and 8 <= a < b
    if t == 23:
        if p == 23:
            return 8 <= a <= 11
        if p == 22:
            if a == 11:
                return True
            if a in (8, 9):
                return n > 0
            return (a == 10 and
                    (n > 6 or (max(T) <= 6 and (n, h, g, T.count(6)) in
                               [(4, 0, 13, 0), (6, 0, 11, 1), (6, 3, 11, 0)])))
        return p == 21 and a in (9, 10) and n >= 10
    return False


def counts(d):
    return tuple(u for i in d for u in (max(0, i), max(0, -i)))


@cache
def star_data(t, shape):
    """Signed support -> (component products e, N0, E0, B0)."""
    p, _, r, R = profile(shape, t)
    dim = r - int(R > 0)
    out = {}
    for d in product(*(range(-b, a+1) for a, b in shape)):
        if sum(max(b*i, -a*i) for i, (a, b) in zip(d, shape)) < 3*(27-t):
            continue
        e = tuple(abs(i)+F(i*(b-a), a+b) for i, (a, b) in zip(d, shape))
        N = 3 + sum(F(i*i, k)-abs(i) for i, k in zip(d, p))
        E = 3 - sum(e)
        if N < 0 or N*R < E*E:
            continue
        B = N - E*E/R if R else N
        if dim == 0 and B:
            continue
        if dim == 1 and rational_root(prod(p) * (R or 1) * B) is None:
            continue
        out[d] = (e, N, E, B)
    return out


def special(t, shape, edges, T):
    stars = star_data(t, shape)
    if t == 22:
        return (shape == ((5, 5), (6, 6)) and edges == (25, 32)
                and T == (4,) + (3,)*56)
    if len(shape) > 2:
        return (shape == ((3, 5), (3, 5), (4, 4)) and edges == (15, 15, 16)
                and T == (3,)*69 and all(
                    e[2] in (0, 1) or (e[2] == 3 and d[:2] == (0, 0)
                                       and abs(d[2]) == 3 and N == F(9, 8))
                    for d, (e, N, E, B) in stars.items()))
    if shape in [((3, 5), (6, 10)), ((4, 4), (6, 10))]:
        return all(not e[0] or e[0] >= 3 for e, *_ in stars.values())
    return (shape[0] == (3, 6) and shape[1] in [(6, 9), (7, 8), (6, 10)]
            and all(e[0] in (0, 2) for e, *_ in stars.values()))


def preliminary():
    summary = {}
    queue = []
    total = Counter()
    for t in range(14, 24):
        rows = sorted(records(t))
        require(len(rows) == len(set(rows)), "duplicate profile")
        short = Counter()
        for shape, edges, T in rows:
            c = len(shape)
            P = sum(map(sum, shape))
            total[t, c, P] += 1
            if c == 1:
                short[shape[0]] += 1
                require(connected(t, shape[0], edges[0], T), (t, shape, edges, T))
            elif t == 23 and c == 2 and P in (22, 23):
                require(profile(shape, 23)[-1] > 0 and T.count(3) <= 69, shape)
                queue.append((shape, edges, T))
            else:
                require(special(t, shape, edges, T), (t, shape, edges, T))
        data = json.dumps(rows, separators=(',', ':')).encode()
        summary[str(t)] = dict(profiles=len(rows), sha256=hashlib.sha256(data).hexdigest(),
                               connected={f"{a}+{b}": k for (a, b), k in short.items()})
    print("Profiles by (missing, components, total vertices):", sorted(total.items()))
    return queue, summary


def overlap(d, e):
    return sum(min(i, j) for i, j in zip(counts(d), counts(e)))


def linear(u, a, v, b):
    return tuple(a*i + b*j for i, j in zip(u, v))


def dot(p, x, y):
    return sum(k*i*j for k, i, j in zip(p, x, y))


def center(d, f, p):
    return sum(F(i*j, k) for i, j, k in zip(d, f, p))


def solutions(shape, anchor):
    """Intersect a sphere with one or two affine constraints in 2D or 3D."""
    p, _, _, R = profile(shape, 23)
    axes = p + (1,) * (23-sum(p))
    w = tuple(F(a-b, a+b) for a, b in shape) + (F(1),)*(23-sum(p))
    require(dot(axes, w, w) == R, "residual norm")
    if anchor is None:
        require(len(axes) == 2, "missing anchor")
        direction = (w[1]*p[1], -w[0]*p[0])
    else:
        require(len(axes) == 3, "excess anchor")
        h = tuple(F(i, k) for i, k in zip(anchor, p)) + (F(3-sum(map(abs, anchor))),)
        k = dot(axes, h, w)
        perp = linear(h, 1, w, -k/R)
        h2 = dot(axes, perp, perp)
        require(h2 == star_data(23, shape)[anchor][-1] > 0, "anchor span")
        a, b, c = [x*s for x, s in zip(w, axes)]
        i, j, l = [x*s for x, s in zip(h, axes)]
        direction = (b*l-c*j, c*i-a*l, a*j-b*i)
        require(dot(axes, h, direction) == 0, "orthogonality")
    D = dot(axes, direction, direction)
    require(D > 0 and not dot(axes, direction, w), "bad normal")
    for d, (_, N, E, B) in star_data(23, shape).items():
        midpoint = tuple(x*E/R for x in w)
        if anchor is None:
            bases = [midpoint]
        else:
            bases = [linear(midpoint, 1, perp, (center(d, anchor, p) + s - E*k/R)/h2)
                     for s in range(-overlap(d, anchor), 2)]
        for base in bases:
            root = rational_root((N-dot(axes, base, base))/D)
            if root is not None:
                for sign in ((1, -1) if root else (1,)):
                    H = linear(base, 1, direction, sign*root)
                    dual = linear(base, 1, direction, -sign*root)
                    require(dot(axes, H, H) == N and dot(axes, H, w) == E, "sphere")
                    yield (d, H, dual)


def maximal(neighbors):
    """Pivoted exhaustive extension with a maximality check at leaves."""
    def extend(chosen, possible, prior):
        if not possible:
            if not prior:
                yield chosen
            return
        pivot = max(possible | prior, key=lambda i: len(neighbors[i] & possible))
        for i in sorted(possible - neighbors[pivot]):
            possible.remove(i)
            yield from extend(chosen + (i,), possible & neighbors[i], prior & neighbors[i])
            prior.add(i)
    yield from extend((), set(range(len(neighbors))), set())


def offsets(d, H, axes):
    return tuple(h - F(i, k) for i, h, k in zip(d+(0,), H, axes))


def capacity(shape, d):
    s = sum(shape, ())
    u = counts(d)
    total = prod(comb(size, pick) for size, pick in zip(s, u))
    return min([69] + [total // (size-pick+1)
                       for size, pick in zip(s, u) if pick])


@cache
def groups(shape, anchor):
    p = tuple(map(sum, shape))
    axes = p + (1,) * (23-sum(p))
    kinds = list(solutions(shape, anchor))
    require(len(kinds) == len(set(kinds)), "duplicate type")
    require(all((d, K, H) in kinds for d, H, K in kinds), "not reflection closed")
    if anchor is not None:
        require(any(d == anchor and not any(offsets(d, H, axes)[:2])
                    for d, H, K in kinds), "anchor omitted")
    adj = [set() for _ in kinds]
    for i, j in combinations(range(len(kinds)), 2):
        d, H, _ = kinds[i]
        f, K, _ = kinds[j]
        b = dot(axes, H, K) - center(d, f, p)
        if b.denominator == 1 and -overlap(d, f) <= b <= 1:
            adj[i].add(j)
            adj[j].add(i)
    result = []
    for clique in maximal(adj):
        caps = Counter()
        cover = [0]*(2*len(axes))
        for index in clique:
            d, H, dual = kinds[index]
            lim = capacity(shape, d)
            caps[d] += lim
            for j, value in enumerate(offsets(d, H, axes)+offsets(d, dual, axes)):
                if value.denominator > 1:
                    cover[j] += lim
        result.append((caps, min(cover), [kinds[i] for i in clique]))
    return result


def moment(shape, edges, n, h, caps):
    _, tau, _, _ = profile(shape, 23)
    stars = star_data(23, shape)
    if sum(caps.values()) < n:
        return False
    for j in range(2):
        best = F(9*h, 8)
        free = n
        parts = []
        for d, lim in caps.items():
            e = stars[d][0][j]
            parts.append((e*(3-e)/2, lim))
        for value, lim in sorted(parts, reverse=True):
            take = min(free, lim)
            best += take*value
            free -= take
            if not free:
                break
        if 2*best < tau[j]*(27-tau[j])-2*edges[j]:
            return False
    return True


def survivors(queue):
    attempts = 0
    prior = Counter()
    final = Counter()
    sums = set()
    for shape, edges, T in queue:
        p = tuple(map(sum, shape))
        P = sum(p)
        n = T.count(3)
        h = len(T)-n
        if any(side == (4, 5) and (m < 19 or 4 not in T)
               for side, m in zip(shape, edges)):
            continue
        stars = star_data(23, shape)
        if not moment(shape, edges, n, h, dict.fromkeys(stars, 69)):
            continue
        prior[P] += 1
        anchors = [None]
        if P == 22:
            anchors = [d for d, params in stars.items()
                       if sum(map(abs, d)) in (2, 3) and params[-1] > 0]
            rest = {d: 69 for d in stars if d not in anchors}
            bound = n*max((stars[d][-1] for d in rest), default=0) + sum(T)-3*n
            require(bound < 24 or not moment(shape, edges, n, h, rest), "no anchor")
        for anchor in anchors:
            attempts += 1
            for caps, cover, kinds in groups(shape, anchor):
                if cover + h < 14 or not moment(shape, edges, n, h, caps):
                    continue
                require(shape == ((4, 5), (6, 8)) and edges[0] == 20, "shape")
                require(sum(v for d, v in caps.items() if d not in [(2, -1), (-2, 1)]) < n,
                        "missing mandatory support")
                for d, H, dual in kinds:
                    for loc in (H, dual):
                        vec = []
                        for (a, b), g, i in zip(shape, offsets(d, loc, p), d):
                            vec += [5*(max(0, i)+a*g), 5*(max(0, -i)-b*g)]
                        require(all(x.denominator == 1 for x in vec), "noninteger sums")
                        sums.add(tuple(map(int, vec)))
                require(max(T) <= 5, "excess degree")
                final[(edges[1], n, T.count(4), T.count(5))] += 1
    print("Screened:", sorted(prior.items()), "orientations:", attempts,
          "surviving cliques:", sorted(final.items()))
    require(final == {(32, 61, 3, 0): 2, (37, 56, 3, 1): 2, (38, 53, 6, 0): 2},
            "unexpected survivors")
    return (dict(screened=[prior[22], prior[23]], attempts=attempts,
                 survivors=[list(k)+[v] for k, v in sorted(final.items())],
                 sums=list(map(list, sorted(sums)))), final)


def quadratics(x, y, z, u):
    return (y*(x+4*y-8*z-2*u), -2*x*x-8*x*y+17*x*z+4*x*u+4*y*z-8*z*z-2*z*u)


@cache
def part(size, residue):
    """All attainable sums indexed by the sum of squares up to 125."""
    choices = [x for x in range(-11, 12) if x % 5 == residue]
    pairs = {(0, 0)}
    for _ in range(size):
        pairs = {(n+x*x, s+x) for n, s in pairs for x in choices if n+x*x <= 125}
    out = defaultdict(set)
    for n, s in pairs:
        out[n].add(s)
    return out


@cache
def row_set(i, f):
    out = set()
    for a in range(-5, 6):
        x = 5*max(i, 0)+4*a
        y = 5*max(-i, 0)-5*a
        spare = 25*f - (25*abs(i) + 10*i*a + 9*a*a)
        six = part(6, 2*a % 5)
        eight = part(8, -2*a % 5)
        for n, zs in six.items():
            for z in zs:
                u = 5*f - x - y - z
                if u in eight.get(spare-n, ()):
                    out.add(quadratics(x, y, z, u))
    return out


def target(m2):
    sizes = (4, 5, 6, 8)
    # Sum of products of pairs of part totals over all rows outside W.
    def moment(i, j):
        common = 20 if max(i, j) < 2 else m2 if min(i, j) >= 2 else 0
        return 25*(sizes[i]*sizes[j] + (12*sizes[i] if i == j else 0) - common)
    xx, xy, xz, xu, yy, yz, yu, zz, zu, uu = (
        moment(i, j) for i, j in combinations_with_replacement(range(4), 2))
    return xy+4*yy-8*yz-2*yu, -2*xx-8*xy+17*xz+4*xu+4*yz-8*zz-2*zu


def final_test(m2, n3, n4, n5):
    answers = set()
    for side in (4, -5):
        for splits in combinations_with_replacement(range(abs(side)+1), n4):
            if sum(splits) != abs(side):
                continue
            terms = [row_set(i if side > 0 else -i, 4) for i in splits]
            terms += [row_set(0, 5)]*n5
            reachable = {(0, 0)}
            for term in terms:
                reachable = {(a+x, b+y) for a, b in reachable for x, y in term}
            answers.update(reachable)
    aim = target(m2)
    hits = sum(x == aim[0] for x, y in answers)
    require(aim not in answers, ("joint solution", m2, aim))
    require(aim == (-1500, 250*m2-9800), aim)
    print("Edges", m2, "target", aim, "attainable pairs", len(answers),
          "first hits", hits, "joint hits 0")
    return dict(target=list(aim), attainable=len(answers), first=hits, joint=0)


def exhaust():
    queue, stages = preliminary()
    screening, final = survivors(queue)
    for vec in screening["sums"]:
        require(quadratics(*vec) == (0, 0), vec)
    last = {str(row[0]): final_test(*row) for row in sorted(final)}
    return dict(stages=stages, screening=screening, final=last)


def as_lines(q, data):
    """Validate raw rows before any conversion that could swallow duplicates."""
    v = q*q + q + 1
    require(v-2*q+1 <= len(data) <= v, "wrong line count")
    require(all(len(row) == q+1 and
                all(type(i) is int and 0 <= i < v for i in row) and
                len(set(row)) == q+1 for row in data), "invalid line")
    rows = [frozenset(row) for row in data]
    require(all(len(a & b) == 1 for a, b in combinations(rows, 2)),
            "invalid intersection")
    return rows


def extend(q, data):
    """Reconstruct for order 12. Other orders only exercise the local procedure."""
    require(type(q) is int and q >= 2, "invalid order")
    V = set(range(q*q+q+1))
    lines = as_lines(q, data)
    while len(lines) < len(V):
        f = {x: q+1-sum(x in L for L in lines) for x in V}
        x = min((p for p in V if f[p]), key=lambda p: (f[p], p))
        S = V.difference(*(L for L in lines if x in L))
        require(f[x] in (1, 2) and len(S) == q*f[x], "local deficiency")
        line = {x}
        if f[x] == 1:
            line.update(S)
        else:
            adj = {p:set() for p in S}
            for L in lines:
                if x not in L:
                    u, v = L & S
                    adj[u].add(v)
                    adj[v].add(u)
            stack = [min(S)]
            color = {stack[0]:0}
            while stack:
                u = stack.pop()
                for v in adj[u]:
                    if v not in color:
                        color[v] = 1-color[u]
                        stack.append(v)
                    require(color[v] != color[u], "odd cycle")
            require(len(color) == len(S), "disconnected local graph")
            line.update(v for v in S if not color[v])
        require(len(line) == q+1 and all(len(L & line) == 1 for L in lines), "not a candidate")
        lines.append(frozenset(line))
    return set(lines)


def toy():
    q = 3
    data = [[q*q+m] + [q*x+(m*x+y) % q for x in range(q)]
            for m in range(q) for y in range(q)]
    data += [[q*q+q]+list(range(q*x, q*(x+1))) for x in range(q)]
    data.append(list(range(q*q, q*q+q+1)))
    expected = set(as_lines(q, data))
    count = 0
    for keep in range(8, 14):
        for sample in combinations(data, keep):
            require(extend(q, sample) == expected, "toy completion")
            count += 1
    require(count == 2380, "missing toy inputs")
    for bad in [data[0]+data[0][:1], data[0][:3]+[data[0][0]], data[1],
                [True]+data[0][1:], [13]+data[0][1:], data[0][1:]]:
        try:
            as_lines(q, [bad]+data[1:])
        except ValueError:
            continue
        raise ValueError("accepted malformed line")
    # In F4 = F2[u]/(u^2+u+1), bit polynomials have machine values 0..3.
    def mul(a, b):
        v = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
        return v ^ (7 if v & 4 else 0)
    four = [[16+m] + [4*x + (mul(m, x) ^ y) for x in range(4)]
            for m in range(4) for y in range(4)]
    four += [[20] + list(range(4*x, 4*x+4)) for x in range(4)]
    four.append([16, 17, 18, 19, 20])
    omit = {4*m+mul(m,m) for m in range(4)} | {16, 20}
    given = [row for k, row in enumerate(four) if k not in omit]
    require(all(sum(j in L for L in given) in (3, 5) for j in range(21)), "dual arc")
    require(extend(4, given) == set(as_lines(4, four)), "deficiency-two example")
    print("Order-3 completions:", count, "order-4 dual arc passed, invalid inputs rejected: 6")


def tests():
    require(rational_root(F(9, 25)) == F(3, 5) and rational_root(2) is None, "square test")
    require(capacity(((4, 5), (6, 8)), (2, -2)) == 24, "support bound")
    edges = list(combinations(range(5), 2))
    for mask in range(1 << len(edges)):
        adj = [set() for _ in range(5)]
        for k, (i, j) in enumerate(edges):
            if mask & (1 << k):
                adj[i].add(j)
                adj[j].add(i)
        got = [frozenset(group) for group in maximal(adj)]
        all_sets = [set(s) for n in range(1, 6) for s in combinations(range(5), n)]
        wanted = {frozenset(s) for s in all_sets
                  if all(j in adj[i] for i, j in combinations(s, 2))
                  and not any(s <= row for row in adj)}
        require(set(got) == wanted and len(got) == len(wanted), "maximal cliques")
    print("Maximal clique checks on all 1024 labelled graphs on five vertices passed")
    toy()


if __name__ == "__main__":
    require(len(sys.argv) == 2 and sys.argv[1] in ("test", "verify", "reproduce"),
            "use test, verify or reproduce")
    if sys.argv[1] in ("test", "reproduce"):
        tests()
    if sys.argv[1] in ("verify", "reproduce"):
        proof = Path(__file__).resolve().parents[2] / "certificates/Plane/profiles.json"
        expected = proof.read_text(encoding="utf-8")
        actual = json.dumps(exhaust(), sort_keys=True, indent=2) + "\n"
        require(expected == actual, "certificate mismatch")
        print("Order-12 numerical exclusions verified for 1 <= t <= 23")
