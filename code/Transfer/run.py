"""Finite checks for order twelve and a complete-list transversal procedure."""
import json
import sys
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True
record = Path(__file__).resolve().parents[2] / "certificates/Transfer/counts.json"
certificate = json.loads(record.read_text(encoding="utf-8"))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def indices(mask):
    while mask:
        i = mask.bit_length() - 1
        yield i
        mask ^= 1 << i


def validate(data, q):
    """Check each ordered input list before converting to incidence masks."""
    require(type(data) is list and 2 <= len(data) <= q, "class count")
    full = (1 << (q*q)) - 1
    blocks = []
    for group in data:
        require(type(group) is list and len(group) == q, "bad class")
        used = 0
        lines = []
        for block in group:
            require(type(block) is list and len(block) == q, "bad block")
            mask = 0
            for x in block:
                require(type(x) is int and 0 <= x < q*q, "point range or type")
                require(not (used >> x) & 1, "duplicate within class")
                used |= 1 << x
                mask |= 1 << x
            require(all((mask & other).bit_count() == 1 for other in blocks),
                    "incorrect cross-class intersection")
            lines.append(mask)
        require(used == full, "incomplete partition")
        blocks.extend(lines)
    return blocks


def candidates(blocks, q):
    """Exact cover by point choices. Branch on a shortest uncovered block."""
    lines_at = [0] * (q*q)
    forbidden = [0] * (q*q)
    for i, block in enumerate(blocks):
        for x in indices(block):
            lines_at[x] |= 1 << i
            forbidden[x] |= block

    def visit(uncovered, available, chosen):
        if not uncovered:
            yield chosen
            return
        best = None
        for i in indices(uncovered):
            options = blocks[i] & available
            if not options:
                return
            if best is None or options.bit_count() < best.bit_count():
                best = options
        for x in indices(best):
            yield from visit(uncovered ^ lines_at[x], available & ~forbidden[x],
                             chosen | (1 << x))

    return list(visit((1 << len(blocks))-1, (1 << (q*q))-1, 0))


def pairs(line):
    return combinations(indices(line), 2)


def eligible_at_score_58(line, fixed):
    """Test the score-58 pattern relative to the currently fixed classes."""
    groups = []
    for h in fixed:
        same = [g for g in groups if all(h & k == 0 for k in g)]
        if len(same) > 1:
            return False
        if same:
            same[0].append(h)
        else:
            groups.append([h])
    if len(groups) != 7 or any(not 4 <= len(g) <= 6 for g in groups):
        return False
    if any((h & k).bit_count() != 1 for g, f in combinations(groups, 2)
           for h in g for k in f):
        return False
    patterns = [{(line & h).bit_count() for h in g} for g in groups]
    return patterns.count({0}) == 1 and patterns.count({1}) == 6


def excess(free, residual, choices):
    counts = Counter(x for line in free for x in indices(line))
    d = [counts[x] - 2*v for x, v in enumerate(residual)]
    if set(d) - {0, 1}:
        return None
    z = sum(v << x for x, v in enumerate(d))
    if z not in free:
        return None
    special = set(pairs(z))
    if special <= choices.keys() and all(
            len(lines) == 2 + (pair in special) for pair, lines in choices.items()):
        return z
    return None

def solve(data, q=12):
    """Outside order twelve only conflict and singleton rules are enabled."""
    if q == 12:
        require(type(data) is list and len(data) == 6, "need six classes")
    known = validate(data, q)
    all_lines = candidates(known, q)
    pool = set(all_lines)
    require(len(pool) == len(all_lines), "duplicate exact-cover output")
    need = q * (q + 1 - len(data))
    holes = set(combinations(range(q*q-1, -1, -1), 2))
    for h in known:
        holes.difference_update(pairs(h))

    def reduce_state(fixed):
        while True:
            open_pairs = holes.copy()
            residual = [q + 1 - len(data)] * (q*q)
            for h in fixed:
                used = set(pairs(h))
                if not used <= open_pairs:
                    return "none", None
                open_pairs -= used
                for x in indices(h):
                    residual[x] -= 1
            if len(fixed) > need or min(residual) < 0:
                return "none", None
            if len(fixed) == need:
                return ("found", tuple(sorted(fixed))) if not open_pairs else ("none", None)
            free = {h for h in pool - fixed if all(p in open_pairs for p in pairs(h))}
            total = len(free) + len(fixed)
            if total < need:
                return "none", None
            choices = {p: [] for p in open_pairs}
            for h in free:
                for pair in pairs(h):
                    choices[pair].append(h)
            if not all(choices.values()):
                return "none", None
            forced = {g[0] for g in choices.values() if len(g) == 1}
            if q == 12:
                for line in free:
                    score = sum(residual[x] for x in indices(line))
                    if score < 58 or (score == 58 and eligible_at_score_58(line, fixed)):
                        forced.add(line)
            if forced:
                fixed = fixed | forced
                continue
            if q == 12 and total <= 140:
                if (need - len(fixed), total - need) == (55, 56):
                    z = excess(free, residual, choices)
                    if z is not None:
                        fixed = fixed | {z}
                        continue
                return "none", None
            return "stall", (fixed, free)

    state, answer = reduce_state(set())
    if state == "stall":
        fixed, free = answer
        if q != 12 or len(fixed) + len(free) > 166:
            return {"status": "undecided", "remaining": len(fixed) + len(free)}
        solutions = set()
        for h in sorted(free):
            outcome, value = reduce_state(fixed | {h})
            if outcome == "found":
                solutions.add(value)
    else:
        solutions = {answer} if state == "found" else set()
    require(len(solutions) <= 2, "unexpected third solution")
    for solution in solutions:
        counts = Counter(pair for h in tuple(known) + solution for pair in pairs(h))
        require(len(counts) == comb(q*q, 2) and set(counts.values()) == {1},
                "solution does not cover all point pairs once")
    return {"status": ["none", "unique", "two"][len(solutions)], "t": len(pool),
            "additions": [[sorted(indices(h)) for h in plane] for plane in sorted(solutions)]}


def net(coords, q):
    return [[[i for i, pt in enumerate(coords) if pt[j] == a] for a in range(q)]
            for j in range(len(coords[0]))]


def prime_net(q, n):
    return net([(x,) + tuple((y-s*x) % q for s in range(n-1))
                for x, y in product(range(q), repeat=2)], q)


def controls(full):
    for q, n in ([(7, 5), (11, 6), (13, 7), (13, 6)] if full else [(7, 5)]):
        answer = solve(prime_net(q, n), q)
        require(answer["status"] == "unique" and answer["t"] == q*(q+1-n),
                "failed prime-field control")
        print("prime control", q, n, answer["t"])
    require(solve(prime_net(5, 2), 5)["status"] == "undecided", "premature exclusion")
    for bad in (0, True, 144, 2.5):
        data = prime_net(7, 5)
        data[0][0][1] = bad
        try:
            validate(data, 7)
        except ValueError:
            continue
        raise RuntimeError("invalid point accepted")
    try:
        validate(prime_net(7, 2) * 2, 7)
    except ValueError:
        pass
    else:
        raise RuntimeError("repeated class accepted")
    z = (1 << 12) - 1
    owner = {p: [1, 2, 3] for p in pairs(z)}
    require(excess([z], [0]*144, owner) == z, "synthetic excess support")
    owner[1, 0] = [1, 2]
    require(excess([z], [0]*144, owner) is None, "corrupt excess accepted")
    print("rejection and unresolved controls passed")

def polar_cliques():
    """Count cliques of size at least 13 through zero, keeping one witness."""
    vertices = list(product(range(3), repeat=4))
    later = [0]*len(vertices)
    for i, j in combinations(range(len(vertices)), 2):
        a, b, c, d = (u-v for u, v in zip(vertices[i], vertices[j]))
        if (a*b + c**2 + d**2) % 3 != 0:
            later[i] |= 1 << j
    stack = [((0,), later[0])]
    counts = Counter()
    witness = None
    while stack:
        path, choices = stack.pop()
        size = len(path)
        if size >= 13:
            counts[size] += 1
            if size == 15:
                witness = path
        while choices and size + choices.bit_count() >= 13:
            first = choices & -choices
            i = first.bit_length()-1
            choices ^= first
            stack.append((path+(i,), choices & later[i]))
    require(counts == {13: 5460, 14: 840, 15: 60}, "polar clique counts")
    require(all((later[i] >> j) & 1 for i, j in combinations(witness, 2)),
            "invalid maximum clique")
    require(certificate["cliques_through_zero_13_to_16"] == [counts[i] for i in range(13, 17)],
            "certificate clique frequencies")
    print("cliques of size 13 to 16", *(counts[i] for i in range(13, 17)))
    print("witness indices in lexicographic order", *witness)


def valid_clique(order):
    if type(order) is not list or len(order) != 15 or order[0] != 0:
        return False
    if any(type(i) is not int or not 0 <= i < 81 for i in order):
        return False
    if sorted(set(order)) != order:
        return False
    for i, j in combinations(order, 2):
        a, b, c, d = ((j//base)%3 - (i//base)%3 for base in (27, 9, 3, 1))
        if (a*b + c*c + d*d) % 3 == 0:
            return False
    return True


def secants():
    rows = []
    for f in range(8):
        for v in range(23):
            u = 66-6*f-3*v
            score = 4*f + 3*v + 2*u
            if u < 0 or score > 59:
                continue
            for i, j, k in product(range(13), repeat=3):
                l = 12-i-j-k
                if (l >= 0 and j+2*k+3*l == 4*f and i+k <= 2*u
                        and k+3*l <= comb(f, 2)):
                    rows.append((score, f, u, (i, j, k, l)))
    require(len(rows) == 7, "small-secant table size")
    print("small-secant table", sorted(rows))

    # Derive uncovered pairs and legal directions directly from incidence.
    symbols = "APQ BRS PRT QST PS QR AR AS AT BP BQ BT".split()
    groups = [[{x for x in symbols if s in x} for s in names]
              for names in ["AB", "P", "Q", "R", "S", "T", ""]]
    for i, triple in enumerate(["QR AS BT", "PS AR BT", "PS AT BQ", "QR AT BP"], 1):
        groups[i].append(set(triple.split()))
    groups[-1] = [set("PRT AS BQ".split()), set("QST AR BP".split())]
    spare = {frozenset(p) for p in combinations(symbols, 2)}
    for row in groups:
        for block in row:
            for p in combinations(block, 2):
                spare.remove(frozenset(p))
    require(len(spare) == 6, "wrong pair count")
    roles = 0
    possible = set()

    def assign(todo):
        nonlocal roles
        if todo:
            pair = todo[0]
            for group in groups:
                if not any(block & pair for block in group):
                    group.append(pair)
                    assign(todo[1:])
                    group.pop()
            return
        roles += 1
        sizes = [[len(b) for b in row] for row in groups]
        for own, extra in product(range(7), repeat=2):
            weights = [sum(s) + (j == extra) for j, s in enumerate(sizes)]
            if weights[own] != 12:
                continue
            other = tuple(sorted(weights[:own]+weights[own+1:]))
            if other[-1] > 10:
                continue
            require(5 not in other and 7 in other, "unaccounted score 59")
            if own != extra and weights[extra] == 7:
                require(other == (7, 7, 7, 8, 9, 9) and sizes[0] == [4, 4],
                        "exceptional profile")
            possible.add(other)
    assign(list(spare))
    require(roles == 351 and len(possible) == 9, "wrong pattern totals")
    print("admissible pair allocations", roles, "score-59 profiles", len(possible))


def budget():
    # Independent recurrence for the best possible sum over components.
    worst = []
    for m in range(63, 83):
        caps = [0]
        for r in range(1, m-54):
            sizes = [0]*7
            for j in range(r):
                sizes[j % 7] += 1
            caps.append(sum(a*b for a, b in combinations(sizes, 2)))
        opt = [0]
        for j in range(1, m+1):
            opt.append(max(opt[j-r]+caps[r] for r in range(1, min(j, m-55)+1)))
        for f in range(m, 83):
            left = 1320*(2*m-f)
            right = 348*f+63*opt[m]+7*min(36*f, 2*m*(f-57)-10*f)
            require(left > right, "failed component bound")
            if f == 82:
                worst.append(left-right)
    require(min(worst) == 4 and certificate["component_gaps_at_82"] == worst, "wrong minimum gap")
    print("list recovery gaps", *worst)
    for u, v, w, z in product(range(3), range(8), range(8), range(23)):
        y = 66 - 15*u - 10*v - 6*w - 3*z
        I = 6*u + 5*v + 4*w + 3*z + 2*y
        N = u+v+w+z+y
        r = u+v+w
        S = 6*u+5*v+4*w
        if (r > 7 or y < 0 or I < (63 if u else 58) or N < 19 or
                S > 12 + comb(r, 2) or 2*S > 36 + comb(r, 2)):
            continue
        require(18*u+10*v+4*w <= min(36, 2*N-10), "large secant cost")
    print("large secant cost passed")

def ternary_remainder(row, basis):
    """A vector is a support mask and a submask of its entries equal to -1."""
    x, negx = row
    while x:
        lead = x.bit_length()-1
        if lead not in basis:
            if negx >> lead:
                negx ^= x
            break
        y, negy = basis[lead]
        # Add the pivot or its negative to zero the leading coefficient.
        if not (negx >> lead):
            negy ^= y
        repeated = x & y & ~(negx ^ negy)
        negx = (negx & ~y) | (negy & ~x) | (repeated & ~negx)
        x = (x ^ y) | repeated
    return x, negx


def extend(basis, row):
    u, v = ternary_remainder(row, basis)
    if u:
        basis[u.bit_length()-1] = (u, v)


def rank_checks():
    # Validate the mask arithmetic independently on all four-coordinate pairs.
    def pack(word):
        return (sum(1 << i for i, v in enumerate(word) if v != 0),
                sum(1 << i for i, v in enumerate(word) if v == 2))
    for w in product(range(3), repeat=4):
        basis = {}
        extend(basis, pack(w))
        for z in product(range(3), repeat=4):
            expected = any(all((x-k*y) % 3 == 0 for x, y in zip(z, w)) for k in range(3))
            require((ternary_remainder(pack(z), basis)[0] == 0) == expected,
                    "ternary pivot error")


def direction_graph():
    points = list(product(range(3), repeat=4))
    future = [set() for _ in points]
    for i, j in combinations(range(81), 2):
        diff = tuple(a-b for a, b in zip(points[i], points[j]))
        if (2*sum(diff)**2 - sum(a*a for a in diff)) % 3 == 1:
            future[i].add(j)

    def paths(start, n):
        if n == 0:
            yield ()
        else:
            for i in start:
                for p in paths(future[i] & start, n-1):
                    yield (i,) + p

    all_sixes = list(paths(set(range(81)), 6))
    every_edge = Counter(p for s in all_sixes for p in combinations(s, 2))
    every_triangle = Counter(p for s in all_sixes for p in combinations(s, 3))
    ntri = sum(1 for _ in paths(set(range(81)), 3))
    require(len(all_sixes) == 162 and ntri == 3645 and len(every_edge) == 1215 and
            set(every_edge.values()) == {2} and len(every_triangle) == 3240 and
            set(every_triangle.values()) == {1}, "direction graph")
    print("direction graph", len(all_sixes), len(every_edge), len(every_triangle), ntri)


def net_statistics():
    """Import the independently reconstructed order-twelve input only."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Latin'))
    from nets import offsets, plus
    rows = offsets()
    points = [(i,) + tuple(plus(v, x) for x in row)
              for i, row in enumerate(rows) for v in range(12)]
    classes = net(points, 12)
    blocks = validate(classes, 12)
    packed = [blocks[k:k+12] for k in range(0, len(blocks), 12)]

    def span(chosen):
        basis = {}
        for group in chosen:
            for line in group:
                extend(basis, (line, 0))
        return basis
    expected = [{33: 15, 34: 20}, {43: 20, 45: 15}, {53: 15, 56: 6},
                {63: 6, 67: 1}, {73: 1}]
    for k, row in enumerate(expected, 3):
        counts = Counter(len(span(ss)) for ss in combinations(packed, k))
        require(counts == row, "subset rank")
        print("net ranks", k, sorted(counts.items()))

    frequencies = Counter()
    for i, omitted in enumerate(packed):
        groups = packed[:i] + packed[i+1:]
        lines = candidates([h for g in groups for h in g], 12)
        require(sorted(lines) == sorted(omitted), "candidate list")
        answer = solve(classes[:i] + classes[i+1:])
        require(answer["status"] == "none", "control should fail")
        base = span(groups)
        for five in combinations(omitted, 5):
            basis = base.copy()
            for h in five:
                extend(basis, (h, 0))
            frequencies[len(basis)] += 1
            if len(basis) == 72:
                remaining = [line for line in lines if line not in five]
                nonzero = [h for h in remaining
                           if ternary_remainder((h | five[0], five[0]), basis)[0]]
                require(bool(nonzero), "no nonzero class")
                extend(basis, (nonzero[0] | five[0], five[0]))
                require(all(not ternary_remainder((h | five[0], five[0]), basis)[0]
                            for h in nonzero), "multiple nonzero classes")
    require(frequencies == {68: 4752, 71: 120, 72: 672}, "partial seventh rank")
    require([frequencies[r] for r in (68, 71, 72)] == certificate["net_ranks_68_71_72"],
            "certificate net frequencies")
    print("net six plus five", sorted(frequencies.items()), "seven nonextensions")

def perpendicular_rank():
    """Use the diagonal form with one negative coordinate in dimension eight."""
    points = []
    for first in range(8):
        for tail in product(range(3), repeat=7-first):
            x = (0,) * first + (1,) + tail
            if (sum(a*a for a in x[:-1]) - x[-1]**2) % 3 == 0:
                points.append(x)
    require(len(points) == 1066, "wrong point count")
    orth = [1 << i for i in range(len(points))]
    for i, x in enumerate(points):
        for j in range(i):
            y = points[j]
            if (sum(a*b for a, b in zip(x, y)) + x[-1]*y[-1]) % 3 == 0:
                orth[i] |= 1 << j
                orth[j] |= 1 << i
    repeated = Counter()
    basis = {}
    for i, row in enumerate(orth):
        for j in indices(row & ((1 << i)-1)):
            column = row & orth[j]
            repeated[column] += 1
            if repeated[column] == 1:
                require(column.bit_count() == 94, "wrong perpendicular size")
                extend(basis, (column, 0))
    require(len(repeated) == 29848 and set(repeated.values()) == {6} and
            len(basis) == 231, "perpendicular incidence")
    require([len(points), len(repeated), column.bit_count(), len(basis)] ==
            certificate["perpendicular_points_planes_column_size_rank"], "certificate incidence")
    print("perpendicular incidence", len(points), len(repeated), len(basis))


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "solve":
        with open(sys.argv[2], encoding="utf-8") as handle:
            print(json.dumps(solve(json.load(handle))))
        return
    if len(sys.argv) != 2 or sys.argv[1] not in ("test", "verify", "reproduce"):
        raise SystemExit("usage: run.py test|verify|reproduce|solve FILE.json")
    full = sys.argv[1] == "reproduce"
    witness = certificate["clique_15"]
    require(valid_clique(witness), "certificate 15-clique invalid")
    require(not valid_clique(witness[:-1] + [witness[-2]]), "duplicate witness")
    require(not valid_clique(witness[:-1] + [81]), "range error undetected")
    controls(full)
    rank_checks()
    budget()
    secants()
    if sys.argv[1] != "test":
        direction_graph()
        polar_cliques()
        net_statistics()
    if full:
        perpendicular_rank()


if __name__ == "__main__":
    main()
