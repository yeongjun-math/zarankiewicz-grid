"""Audit affine nonextensions. Use reproduce for the complete finite proof."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from nets import check, groups, nets, offsets, plus

here = Path(__file__).resolve().parent
gold = here.parents[1] / 'certificates' / 'Latin' / 'counts.json'
rankkeys = '012 123 124 126 134 135 136 146 246'.split()
branches = [f'G{j}' for j in (*range(19, 24), *range(19))]


def extended(points, output):
    """Check all candidate lines and solve the binary system on 0135."""
    labels = [sum(1 << (12*k + p[k]) for k in (0, 1, 3, 5)) for p in points]
    ids = {(i, j): h for h, (i, j) in enumerate(
        (pair for pair in combinations(range(144), 2) if not labels[pair[0]] & labels[pair[1]]))}
    check(len(ids) == 7128, 'bad pair count')
    lines = [tuple(sorted(map(int, s.split()))) for s in output.splitlines()]
    check(len(lines) == len(set(lines)) == 576, 'candidate duplication or omission')
    columns = []
    for t in lines:
        check(len(t) == len(set(t)) == 12 and t[0] >= 0 and t[-1] < 144, 'bad transversal')
        columns.append(sum(1 << ids[pair] for pair in combinations(t, 2)))
    basis, kernel = {}, [0]
    for i, v in enumerate(columns):
        w = 1 << i
        while v:
            k = v.bit_length() - 1
            if k not in basis:
                basis[k] = (v, w)
                break
            y, z = basis[k]
            v, w = v ^ y, w ^ z
        else:
            check(len(kernel) <= 2, 'unexpected nullity')
            kernel += [u ^ w for u in kernel]
    v, w = (1 << len(ids)) - 1, 0
    while v:
        y, z = basis[v.bit_length() - 1]
        v, w = v ^ y, w ^ z
    sizes = []
    for u in kernel:
        mask = w ^ u
        v = 0
        for i, col in enumerate(columns):
            if (mask >> i) & 1:
                v ^= col
        check(v == (1 << len(ids)) - 1, 'failed solution check')
        sizes.append(mask.bit_count())
    return ' '.join(map(str, [63, '0135', len(lines), len(basis), *sorted(sizes)]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['test', 'verify', 'reproduce'])
    parser.add_argument('--only', nargs='+', help='recompute these named jobs only')
    parser.add_argument('--workers', type=int, default=2)
    parser.add_argument('--resume', type=Path, help='directory of explicit local checkpoints')
    args = parser.parse_args()
    check(1 <= args.workers <= 16, 'choose 1 to 16 workers')
    expected = json.loads(gold.read_text())
    tables = {**nets(), **groups()}
    keys = ['test', 'more', *tables, *branches, *('rank'+x for x in rankkeys)]
    check(len(keys) == len(set(keys)) == 57 and set(expected) == set(keys), 'bad job manifest')
    words = offsets()
    raw = '\n'.join(' '.join(''.join(chr(97+plus(x,t)) for x in range(12)) for t in w[1:])
                    for w in words) + '\n'
    check(sha256(raw.encode()).hexdigest() ==
          '9517bffe703357b22cb16fbdd8a19196414c1e87b47b919c041ee940e3277113', 'net digest')
    points = [(i,) + tuple(plus(x, t) for t in w) for i, w in enumerate(words) for x in range(12)]
    tables['012'] = [3*(x//3 ^ y//3)+(x+y)%3 for x in range(12) for y in range(12)]
    if args.only:
        chosen = args.only
        check(set(chosen) <= set(keys) and len(chosen) == len(set(chosen)), 'bad job names')
    elif args.mode == 'test':
        chosen = ['test', '126']
    elif args.mode == 'verify':
        chosen = ['test', 'G17', 'more', 'A4', '123', 'rank123']
    else:
        chosen = keys
    # Reconcile published totals independently of the mode's live branch selection.
    g = Counter()
    for k in branches:
        row = expected[k].split()
        check(len(row)==8 and k=='G'+row[1] and row[0]=='G', 'bad G row')
        g[row[3]] += int(row[4])
    check(g == {'310':12288, '220':18432, '400':1536}, 'orbit totals')
    check([sum(int(expected[k].split()[j]) for k in branches) for j in (6,7)]
          == [13383748,338415778], 'pencil totals')
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'pencils'
        compile_cmd = [os.environ.get('CXX', 'c++'), '-O3', '-std=c++17', 'pencils.cpp']
        subprocess.run([*compile_cmd, '-o', str(exe)], cwd=here, check=True)
        for bad in ['1', '0 '*144, ' '.join(map(str, tables['123']))+' 0']:
            rejected = subprocess.run([exe, '123'], input=bad, text=True, capture_output=True)
            check(rejected.returncode == 1, 'malformed input not rejected')
        if args.resume:
            stamp = sha256()
            for path in (here / 'pencils.cpp', here / 'nets.py', Path(__file__), gold):
                stamp.update(path.read_bytes())
            state = args.resume / stamp.hexdigest()
            state.mkdir(exist_ok=True, parents=True)

        def run_one(key):
            if args.resume:
                receipt = state / (key + '.txt')
                if receipt.exists() and receipt.read_text() == expected[key] + '\n':
                    return key + ' resumed'
            kind = 'rank' if key.startswith('rank') else key
            if key == 'more':
                data = [x for p in points for x in p]
            else:
                data = tables.get(key.removeprefix('rank'), [])
            output = subprocess.run([exe, kind], input=' '.join(map(str, data)), text=True,
                                    stdout=subprocess.PIPE, check=True).stdout.strip()
            if key == 'more':
                output = extended(points, output)
            check(output == expected[key], 'mismatched job ' + key + ' produced ' + output)
            if args.resume:
                receipt.write_text(output + '\n')
            return key + ' passed'

        with ThreadPoolExecutor(args.workers) as workers:
            # Keep printed output independent of job completion order by using the ordered iterator.
            for key in workers.map(run_one, chosen):
                print(key, flush=True)
    print(f'Latin: {len(chosen)}/{len(keys)} jobs. ' +
          ('All branches checked.' if len(chosen)==len(keys) else 'Partial check only.'))


if __name__ == '__main__':
    main()
