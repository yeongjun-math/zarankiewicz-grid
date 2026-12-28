#!/usr/bin/env python3
"""Witness checks and complete integer searches for the bordered plane section."""
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
import argparse
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CERT = HERE.parents[1] / 'certificates' / 'Trees'
PLANE = (7, 25, 97, 42, 82, 76, 52)
TOTAL = (0, 0, 0, 1, 2, 5, 8, 12, 16, 20, 25, 30, 36, 42, 63)
LOAD = (0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 6, 21)
DETAIL = '1,2 1,2 2,0 4,1 6,1 8,0 16,0 24,5 | 1,0 2,2 2,2 4,0 8,1 9,1 16,0 20,5 | 2 24 1 4 1'
COLUMNS = 'axis shapes orientations representatives pairs stars survivors'
FIVE = (794, 85, 6145, 2182, 469, 1, 0)


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def recount(rows, u):
    check(len(rows) == 8, 'eight rows required')
    check(all(type(m) is int and 0 <= m < 256 for m in rows), 'invalid row mask')
    check(all((m & 127) | a == a for m, a in zip(rows, PLANE)), 'non-flag in the core')
    check(sum(m.bit_count() for m in rows) == 21 + u, 'wrong size')
    count, load = 0, Counter()
    for i, j in combinations(range(8), 2):
        col = [c for c in range(8) if (rows[i] & rows[j]) >> c & 1]
        for x, y in combinations(col, 2):
            count += 1
            for r in (i, j):
                load[r, x] += 1
                load[r, y] += 1
    return count, max(load.values(), default=0)


def fano(data):
    check(all((x & y).bit_count() == 1 for x, y in combinations(PLANE, 2)), 'plane')
    lines = data.splitlines()
    check(len(lines) == 16 and lines[0] == '30109136 29416382', 'bad enumeration totals')
    for u, line in enumerate(lines[1:], start=1):
        fields = line.split()
        check(len(fields) == 19 and all(x.isascii() and x.isdecimal() for x in fields),
              'bad witness encoding')
        a = list(map(int, fields))
        check(a[:3] == [u, TOTAL[u-1], LOAD[u-1]], 'unexpected table')
        t, d = recount(a[3:11], u)
        s, h = recount(a[11:], u)
        check(t == a[1] <= s and h == a[2] <= d, 'incorrect extremal witness')
    check(tuple(sorted(TOTAL)) == TOTAL and tuple(sorted(LOAD)) == LOAD, 'nonmonotone')


def greedy(q):
    n = q*q + q + 1
    m, chosen = n, 0
    while m >= chosen:
        last = 2*chosen + 1 + int(m > chosen)
        m -= (q+1)*m // (n-chosen)
        chosen += 1
    return last


def five(data):
    lines = data.splitlines()
    check(len(lines) == 3 and lines[0] == DETAIL and lines[1] == COLUMNS, 'shape detail')
    check(lines[2] == ' '.join(map(str, FIVE)), 'unexpected search counts')
    a, b, c = lines[0].split(' | ')
    rows, cols = [list(tuple(map(int, x.split(','))) for x in part.split()) for part in (a, b)]
    arrows = list(map(int, c.split()))
    # Independently recount the last failed inequality on rectangle 0.
    check(sum(d for _, d in rows) == sum(d for _, d in cols) == 11, 'deficit sum')
    (x, dx), (y, dy) = [(m, d) for m, d in cols if m & 1]
    in0 = sum(m & 1 for m in arrows)
    slack = dx + dy + dx*dy + x.bit_count() + y.bit_count() + in0 - 5
    missed = sum(max(0, w-dx-x.bit_count()) for m, w in rows if m & y and not m & x)
    check(slack == 1 and missed == 4 and slack < missed, 'failed to exclude the last pair')


def axis_check():
    # Independently grow a graph by adding one labelled edge at a time.
    states = {()}
    for label in range(5):
        nxt = set()
        for tags in states:
            vertices = [*tags, 0, 0]
            for i, j in combinations(range(len(vertices)), 2):
                if vertices[i] & vertices[j]:
                    continue
                v = vertices.copy()
                v[i] += 1 << label
                v[j] += 1 << label
                nxt.add(tuple(sorted(x for x in v if x)))
        states = nxt
    check(len(states) == FIVE[0], 'one-axis count')
    maps = [tuple(sum(1 << p[i] for i in range(5) if m >> i & 1) for m in range(32))
            for p in permutations(range(5))]
    transforms = {a: [tuple(sorted(table[x] for x in a)) for table in maps] for a in states}

    def mandatory_ok(a, b):
        if any((x & y).bit_count() > 1 for x in a for y in b):
            return False
        return all(sum(bool(x & z) and bool(y & z) for z in b) <= 1 + bool(x & y)
                   for x, y in combinations(a, 2))

    shapes = directions = orbits = 0
    for a in states:
        if min(transforms[a]) < a:
            continue
        stabilizer = [i for i, t in enumerate(transforms[a]) if t == a]
        for b in states:
            if min(transforms[b]) < a or min(transforms[b][i] for i in stabilizer) < b:
                continue
            if any(t == a and transforms[a][i] < b for i, t in enumerate(transforms[b])):
                continue
            if not mandatory_ok(a, b):
                continue
            shapes += 1
            free = [(i, j) for i, j in combinations(range(5), 2)
                    if not any(m >> i & 1 and m >> j & 1 for m in a+b)]
            directions += 1 << len(free)
            # Burnside's lemma. A permutation acts on the free unordered
            # pairs, with signs recording direction reversals. A cycle with
            # an odd sign sum prevents fixed choices. Otherwise it gives two.
            fixed = []
            for h, table in enumerate(maps):
                for flip, target in enumerate(((a, b), (b, a))):
                    if (transforms[a][h], transforms[b][h]) != target:
                        continue
                    todo = set(free)
                    z = 1
                    while todo and z:
                        edge = next(iter(todo))
                        parity = 0
                        while edge in todo:
                            todo.remove(edge)
                            i, j = (table[1 << r].bit_length()-1 for r in edge)
                            parity ^= flip ^ int(i > j)
                            edge = min(i, j), max(i, j)
                        z *= 0 if parity else 2
                    fixed.append(z)
            check(fixed and sum(fixed) % len(fixed) == 0, 'orbit divisibility')
            orbits += sum(fixed) // len(fixed)
    check((shapes, directions, orbits) == FIVE[1:4], 'oriented shapes')


def reject(fn, arg):
    try:
        fn(arg)
    except ValueError:
        return
    raise ValueError('accepted a corrupted certificate')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode', choices=('test', 'verify', 'reproduce'))
    mode = cli.parse_args().mode
    tables = {name: (CERT / (name + '.txt')).read_text(encoding='ascii') for name in ('fano','five')}
    fano(tables['fano'])
    five(tables['five'])
    checks = {7:23, 8:28, 9:32, 11:42, 13:52, 16:69, 17:74, 19:86}
    check(all(greedy(q) == u for q, u in checks.items()), 'greedy interval')
    if mode == 'test':
        reject(fano, tables['fano'].replace('7 25', '999 25', 1))
        reject(fano, tables['fano'] + tables['fano'].splitlines()[-1])
        reject(fano, tables['fano'].replace('7 25', '8 25', 1))
        reject(five, tables['five'].replace('469 1 0', '469 1 1'))
        reject(five, tables['five'].replace('24,5', '24,4'))
        check(recount([*PLANE, 128], 1) == (0, 0), 'small example')
        print('Trees test passed, including five malformed records')
    else:
        axis_check()
        print('Trees witnesses, greedy intervals, final exclusion and 2182 orientation orbits verified')
    if mode == 'reproduce':
        with tempfile.TemporaryDirectory() as td:
            for name in tables:
                exe = Path(td).resolve() / name
                subprocess.run([os.environ.get('CXX','c++'), '-O3', '-std=c++17',
                                str(HERE / (name+'.cpp')), '-o', str(exe)], check=True)
                result = subprocess.run([str(exe)], check=True, text=True, stdout=subprocess.PIPE)
                check(result.stdout == tables[name], 'different enumeration for ' + name)
        print('Trees full integer searches matched both certificates')


if __name__ == '__main__':
    main()
