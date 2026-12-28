"""Reconstruct the affine finite searches or check a saved enumerator stream."""
import argparse
import hashlib
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SAVED = ROOT / "certificates" / "Affine" / "frontier.txt"
EXPECTED = "840f5cbd105482aa6083d694c2837b27e0d79a1c50f4e9f14979aab94167cb22"
C = range(3)
CELLS = tuple(product(C, repeat=2))
PAIRS = tuple(combinations(C, 2))
BITS = tuple(1 << i for i in range(12))
ALL = sum(BITS)
SEEDS = tuple(map(sum, combinations(BITS, 3)))


def check(ok, description):
    if not ok:
        raise ValueError(description)


def tables(data):
    """Validate syntax, margins and normalization before indexing any entry."""
    records = defaultdict(list)
    matrices = {5: [], 6: []}
    totals = []
    check(len(set(data.splitlines())) == len(data.splitlines()), "repeated record")
    for line in data.splitlines():
        tag, *args = line.split()
        if tag == 'P':
            check(len(args) == 4 and all(len(a) == 9 and set(a) <= set('0123456') for a in args),
                  "color table encoding")
            x, y, a, b = [tuple(map(int, t)) for t in args]
            for t in (x, y):
                check(min(t) and all(sum(t[3*i:3*i+3]) == sum(t[i::3]) == 12 for i in C),
                      "shape margins")
                check(t[::3] <= t[1::3] <= t[2::3], "unordered colors")
            for j, h in enumerate((a, b)):
                check(all(sum(h[3*i:3*i+3]) == x[3*j+i] and sum(h[i::3]) == y[3*j+i]
                          for i in C), "pair margins")
            records[x, y].append((a, b))
        elif tag == 'M':
            d = int(args[0])
            check(d in matrices and len(args) == d+1, "matrix rank")
            check(all(len(a) == 12-d and set(a) <= set('012') for a in args[1:]), "row encoding")
            rows = [tuple(map(int, a)) for a in args[1:]]
            cols = list(zip(*rows))
            check(rows == sorted(rows) and cols == sorted(cols), "unsorted matrix")
            check(all(sum(r) % 3 == 2 for r in rows) and all(sum(c) % 3 == 1 for c in cols),
                  "wrong matrix sums")
            matrices[d].append(rows)
        else:
            totals.append(line)
    check(totals == ['C 63 16813258', 'D 5 75', 'D 6 25060'], "frontier totals")
    check((len(records), sum(map(len, records.values()))) == (53, 131), "pair totals")
    check(tuple(map(len, matrices.values())) == (75, 843), "matrix totals")
    return records, matrices


def row_sort(shape, shared_is_second):
    indices = (0, 1, 2) if shared_is_second else (0, 2, 1)
    perm = sorted(C, key=lambda c: [shape[3*i+c] for i in indices])
    return tuple(shape[3*i+c] for i in indices for c in perm), perm


def oriented_tables(records, shapes, i, j):
    """Coloring i omits outer row i. Reorder the two tables to share row k."""
    k = 3-i-j
    x, left = row_sort(shapes[i], k < j)
    y, right = row_sort(shapes[j], k < i)
    for a, b in records.get((x, y), []):
        undo = [3*left.index(r)+right.index(s) for r, s in CELLS]
        yield (tuple(a[v] for v in undo), tuple(b[v] for v in undo))


@lru_cache(None)
def planes(x, y):
    """All nonnegative tables with row sums x, column sums y."""
    def rows(n):
        for i in range(n+1):
            for j in range(n-i+1):
                yield i, j, n-i-j
    out = []
    for first, second in product(rows(x[0]), rows(x[1])):
        last = tuple(c-a-b for c, a, b in zip(y, first, second))
        if min(last) >= 0 and sum(last) == x[2]:
            out.append(first+second+last)
    return out


def cube(ab, ac, bc):
    # Fix first color. The three slices must add entrywise to bc.
    options = [planes(ab[3*i:3*i+3], ac[3*i:3*i+3]) for i in C]
    last = set(options[2])
    for x, y in product(*options[:2]):
        z = tuple(t-u-v for t, u, v in zip(bc, x, y))
        if z in last:
            yield x+y+z


def patterns():
    # Each coloring assigns a permutation of 012 to center and two outer rows.
    for coloring in product(permutations(C), repeat=3):
        result = [9*coloring[0][0]+3*coloring[1][0]+coloring[2][0]]
        for row in C:
            i, j = [c for c in C if c != row]
            p = 1 + int(row > j)
            q = 1 + int(row > i)
            result.append(3*coloring[i][p]+coloring[j][q])
        yield tuple(result)


def recolor(records):
    options = list(patterns())
    available = sorted({x for x, y in records})
    usable = [x for x in available if row_sort(x, False)[0] in available]
    check(len(available) == 11 and len(usable) == 3, "partner counts")
    inventory = Counter()
    after = Counter()
    names = {'336363633':'P', '444444444':'Q', '336453543':'R'}
    for choice in product(usable, repeat=3):
        key = ''.join(names[''.join(map(str,x))] for x in choice)
        for group in product(*(oriented_tables(records, choice, i, j) for i, j in PAIRS)):
            central, others = zip(*group)
            for t in cube(*central):
                inventory[key] += 1
                # Shared outer row for pair 01 is 2, for 02 is 1, for 12 is 0.
                counts = [t, *reversed(others)]
                feasible = [p for p in options if all(row[h] for row, h in zip(counts,p))]
                for i, j in permutations(range(4),2):
                    if any(total and sum(counts[j][v] for v in {p[j] for p in feasible if p[i]==h}) < 6
                           for h, total in enumerate(counts[i])):
                        break
                else:
                    after[key, len(feasible), max(map(max,counts))] += 1
    check(inventory == {'PPP':1438, 'PPR':32, 'PRP':32, 'RPP':32, 'QQQ':144}, "cube counts")
    check(after == {('PPP',10,3):3, ('QQQ',24,2):144}, "neighborhood test")
    print("Affine recolorings: 63 shapes, 16813258 comparisons, 131 pass. "
          "Cubes PPP 3 x 10 patterns, QQQ 144 x 24 patterns. Line limits 70 and 48.")


@lru_cache(None)
def coordinates(d):
    """Each pair of bit sets stores where an evaluation is +1 or -1."""
    one, two = [], []
    for i in range(d):
        one.append(sum(1 << j for j in range(3**d) if j//(3**i)%3 == 1))
        two.append(sum(1 << j for j in range(3**d) if j//(3**i)%3 == 2))
    return tuple(zip(one,two))


@lru_cache(None)
def eval_column(v):
    # Every linear functional on the d-space is present, including zero.
    a = b = 0
    for m, (x, y) in zip(v,coordinates(len(v))):
        if m == 0:
            continue
        if m == 2:
            x, y = y, x
        a, b = ((a & ~(x|y)) | (x & ~(a|b)) | (b & y),
                (b & ~(x|y)) | (y & ~(a|b)) | (a & x))
    return a,b


def sides(m):
    d = len(m)
    dual_columns = [tuple((-v)%3 for v in row) for row in m]
    return (coordinates(d)+tuple(eval_column(c) for c in zip(*m)),
            tuple(eval_column(c) for c in dual_columns)+coordinates(12-d))


def closure(cols):
    d = max(max(u,v).bit_length() for u,v in cols)  # 3^rank, by systematic form
    check(d in (243,729,2187), "functional count")
    @lru_cache(None)
    def close(seed):
        s = seed
        while True:
            active = (1<<d)-1
            for i, (a, b) in zip(BITS, cols):
                if i & s:
                    active &= ~(a|b)
            if active.bit_count() <= 3:
                return ALL
            lookup = {}
            updated = s
            for i, (a,b) in zip(BITS, cols):
                if i & s:
                    continue
                key = a&active, b&active
                if key == (0,0):
                    updated |= i
                else:
                    if key[::-1] in lookup:
                        updated |= i | lookup[key[::-1]]
                    lookup[key] = lookup.get(key,0) | i
            if updated == s:
                return s
            s = updated
    return close


def analyze(close, h=0, free=0):
    triples = set()
    for seed in SEEDS:
        s = close(seed | free)
        if h:
            while s != ALL:
                updated = s
                for rel in (h, ALL^h):
                    left = rel & ~s
                    if left.bit_count() == 1:
                        updated |= left
                if updated == s:
                    break
                s = close(updated)
        if s == ALL:
            return None
        if s.bit_count() == 9:
            triples.add(ALL^s)
    # Count distinct replaceable triples, not the number of seeds giving each.
    freq = Counter(t|i for t in triples for i in BITS if not t&i)
    return max(freq.values(), default=0)


def forbidden_relations(cols, close):
    repeated = [bit for bit, v in zip(BITS,cols) if cols.count(v) > 1]
    inside = repeated or list(BITS[:6])
    outside = [i for i in BITS if i not in inside]
    check(len(inside)==6, "six coordinates")
    relations = list(map(sum, combinations(BITS, 2)))
    relations.extend(sum(i)+sum(j) for i,j in product(combinations(inside,2), combinations(outside,2)))
    check(len(set(relations)) == 291, "relation counts")
    for h in relations:
        common = h.bit_count()==2 and len({v for i,v in zip(BITS,cols) if i&h})==1
        verdict = analyze(close,h,h if common else 0)
        check(verdict is None or verdict >= 3, f"unexcluded binary relation {h}")
    return len(relations)


def eliminate(matrices):
    for rank, family in matrices.items():
        survive = after = rejected = 0
        for m in family:
            both = sides(m)
            closures = [closure(cols) for cols in both]
            verdicts = [analyze(close) for close in closures]
            if None not in verdicts:
                survive += 1
                if max(verdicts)<3:
                    after += 1
                    for cols, close in zip(both,closures):
                        rejected += forbidden_relations(cols, close)
            for close in closures:
                close.cache_clear()
        result = (survive,after,rejected)
        check(result == ((10,0,0) if rank==5 else (154,10,5820)), f"rank {rank} {result}")
        print(f"Affine rank {rank}: {len(family)} matrices, {survive} after closure, "
              f"{after} after recoloring, {rejected} binary hypotheses rejected.")


def reference_closure(columns, seed):
    """Slow independent control. Use row operations on the columns."""
    active = [list(c) for c in columns]
    zero = [0]*len(active[0])
    known = seed
    pivot_count = 0
    while True:
        for j, col in enumerate(active):
            if known & BITS[j] and col != zero:
                k = next(i for i,x in enumerate(col) if x)
                pivot_count += 1
                active = [[(y-col[k]*a[k]*x)%3 for x,y in zip(col,a)] for a in active]
                break
        else:
            if len(zero)-pivot_count <= 1:
                return ALL
            previous = known
            for j, col in enumerate(active):
                if col == zero or [(-x)%3 for x in col] in active:
                    known |= BITS[j]
            if previous == known:
                return known


def test(data):
    _, matrices = tables(data)
    controls = 0
    for d, group in matrices.items():
        identity = [tuple(int(i==j) for j in range(d)) for i in range(d)]
        for m in (group[0],group[len(group)//2],group[-1]):
            ordinary = identity + list(zip(*m))
            optimized = closure(sides(m)[0])
            for seed in SEEDS:
                check(reference_closure(ordinary,seed)==optimized(seed), "closure disagreement")
                controls += 1
    check(controls == 1320, "closure control count")
    for test_input in [data[:-10], data+data.splitlines()[0]+'\n', data.replace("P ","P 0",1),
                       data.replace("M 5 ","M 5 3",1)]:
        try:
            tables(test_input)
        except ValueError:
            pass
        else:
            raise ValueError("corruption accepted")
    for v in product(C, repeat=4):
        a,b = eval_column(v)
        for i in range(81):
            value=sum(s*(i//(3**j)%3) for j,s in enumerate(v))%3
            check(((a>>i)&1) - ((b>>i)&1) == (0,1,-1)[value], "field arithmetic")
    check(len(set(patterns())) == 216, "patterns")
    check(len(planes((1,1,1),(1,1,1))) == 6, "permutation matrices")
    print("Affine: 1320 quotient checks, 6561 ternary evaluations, permutation and input checks passed.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("test", "verify", "reproduce"))
    mode = parser.parse_args().action
    data = SAVED.read_text(encoding='ascii')
    check(hashlib.sha256(data.encode('ascii')).hexdigest() == EXPECTED, 'certificate integrity')
    if mode == "test":
        test(data)
        return
    if mode == "reproduce":
        with tempfile.TemporaryDirectory() as work:
            exe = Path(work)/"enumerate"
            src = Path(__file__).with_name("enumerate.cpp")
            subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",str(src),"-o",str(exe)],
                           check=True)
            generated = subprocess.run([str(exe)], capture_output=True, check=True, text=True).stdout
            check(generated == data, "frontier differs from enumeration")
            data = generated
        print("Affine: full C++17 frontier regenerated and matched.")
    records, matrices = tables(data)
    recolor(records)
    eliminate(matrices)


if __name__ == '__main__':
    main()
