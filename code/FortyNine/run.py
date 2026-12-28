"""Reconstruction of the 472-mark obstruction and its upper witnesses."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from math import comb
import os
import re
import subprocess
import sys

SRC = Path(__file__).resolve().parent
DATA = SRC.parents[1] / "certificates" / SRC.name
if not __debug__ or sys.version_info < (3, 10):
    raise SystemExit("Python 3.10+ with assertions enabled is required.")


def read(name):
    return (DATA / name).read_text(encoding="ascii").splitlines()


def histogram(vectors):
    counts = Counter((x & y).bit_count() for x, y in combinations(vectors, 2))
    assert sum(counts.values()) == comb(58, 2)
    assert sum(comb(j, 2) * v for j, v in counts.items()) == 49
    return tuple(counts[i] for i in range(max(counts) + 1))


def examples():
    raw = read("boards.txt")
    assert len(raw) == 19 * 59
    seen = set()
    expected = ["board,row1,row2,col1,col2"]
    profiles = []
    for b in range(19):
        name = raw[59*b]
        assert name == f"B{b+1:02}"
        rows = raw[59*b+1:59*b+59]
        assert all(len(r) == 58 and set(r) <= set("01") for r in rows)
        assert sum(r.count("1") for r in rows) == 472
        row_bits = [int(r[::-1], 2) for r in rows]
        col_bits = [int("".join(c), 2) for c in zip(*rows)]
        key = tuple(sorted((histogram(row_bits), histogram(col_bits))))
        assert key not in seen
        seen.add(key)
        profiles.append(f"{name} 472 49 {key[0]} {key[1]}")
        rects = []
        # Pair each column pair with all previous rows that contain it.
        used = {}
        for k, row in enumerate(rows):
            for j, l in combinations([i for i, v in enumerate(row) if v == "1"], 2):
                prev = used.setdefault((j, l), [])
                rects.extend((i, k, j, l) for i in prev)
                prev.append(k)
        assert len(rects) == 49
        expected.extend(name + "," + ",".join(map(str, r)) for r in sorted(rects))
    assert expected == read("rectangles.csv") and profiles == read("profiles.txt")
    print("19 distinct unordered histogram pairs, 472 marks each, 931 rectangles checked")


def run(mode, wd):
    def build(name):
        exe = wd / name
        subprocess.run([os.getenv("CXX", "c++"), "-O3", "-std=c++17",
                        SRC / (name + ".cpp"), "-o", exe], check=True, cwd=wd)
        return exe

    def execute(*args, data=b""):
        result = subprocess.run(args, input=data, stdout=subprocess.PIPE, cwd=wd, check=True)
        return result.stdout.decode("ascii").splitlines()

    archive = read("graphs.txt")
    assert len(archive) == len(set(archive)) == 2107
    cert = read("leaves.txt")
    program = build("placements")
    actual = execute(program, DATA / "graphs.txt")
    assert actual == cert
    counts = Counter()
    for line in actual[2:]:
        m = re.fullmatch(r"  line=(\d+) case=(10A|10B|11|21|24|26) multiplicity=(\d+)", line)
        assert m and 1 <= int(m[1]) <= len(archive)
        counts[m[2]] += int(m[3])
    assert counts == {"10A": 6, "10B": 100, "11": 63, "21": 1, "24": 8, "26": 1}
    print("Labelled placements by terminal hypothesis", dict(counts), flush=True)
    print("The six contradictions are proved in Section 17 of the report.")
    if mode == "verify":
        print("Stored graph list only. Run reproduce to regenerate the list.")
        return
    stats = execute(build("reduction"))
    assert stats[-1] == ("parameters 1864 total 1205181 positive 1205174 small 25 "
                         "after_bounds 287586 mid 285462 high 2106")
    print(stats[-1], flush=True)
    middle = (wd / "middle.txt").read_bytes()
    pool = set(middle.splitlines())
    assert len(pool) == len(middle.splitlines()) == 285462
    kept = 0
    for record in pool:
        f = record.split()
        m,n,V,U,I,J,w,h = map(int, f[:8])
        assert len(f) == 12 and 10 <= h <= 28 and 0 <= V <= U <= 2
        assert 0 <= 8+U-m <= 2 and 0 <= 8+V-n <= 2
        assert len(f[8]) == m and len(f[9]) == n
        assert all(sum(a-65 for a in word) == h for word in f[8:10])
        if U == V:
            assert b" ".join(f[i] for i in (1,0,3,2,5,4,6,7,9,8,11,10)) in pool
            if (f[10], f[8]) > (f[11], f[9]):
                continue
        kept += 1
    assert kept == 182755
    generated = [r for r in pool if 10 <= int(r.split()[7]) <= 12]
    del pool
    print("Middle profiles after transpose selection", kept, flush=True)
    graphs = execute(build("third"), data=middle)
    assert sorted(graphs) == sorted(archive)
    print("All 2107 graph records regenerated, including multiplicity.", flush=True)
    # The saved order indexes the terminal certificate. The graph multiset
    # is now proved equal, so the placement check above applies unchanged.
    # The auxiliary line numbers in checks.txt refer to a fixed order
    # within each h. The independent generator visits profiles in a
    # different order. Check the entire multiset before assigning indices.
    direct = (DATA / "direct.txt").read_bytes()
    assert len(generated) == 707 and sorted(generated) == sorted(direct.splitlines())
    print("Matched all 707 auxiliary inputs at h=10,11,12.", flush=True)
    comparison = execute(program, DATA / "first.txt", DATA / "second.txt", data=direct)
    assert comparison == read("checks.txt")
    print("Checks on the two archived lists and all labelled graphs for h=10,11,12 passed.")


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in ("test", "verify", "reproduce"):
        raise SystemExit("Choose test, verify or reproduce.")
    examples()
    if sys.argv[1] != "test":
        with TemporaryDirectory() as temp:
            run(sys.argv[1], Path(temp).resolve())
