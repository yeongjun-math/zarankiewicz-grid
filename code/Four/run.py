"""Cross-check the profile ledger or repeat both finite obstructions."""
import argparse
import itertools as it
import os
from pathlib import Path
import shlex
import subprocess
import tempfile
from collections import Counter
from functools import lru_cache

HERE = Path(__file__).resolve().parent
LOG = HERE.parents[1] / "certificates" / "Four" / "profiles.txt"
D = range(4)
F = range(3)
PAIRS = list(it.combinations(D, 2))


def require(ok):
    if not ok:
        raise ValueError("Invalid four-direction ledger or search result")


def count_geometry():
    """Independent triangle count, covering a least-supported edge first."""
    vertices = list(it.permutations(D, 2))
    edges = frozenset((x, y) for x, y in it.combinations(vertices, 2)
                      if x[0] != y[0] and x != y[::-1])
    triples = [frozenset(it.combinations(t, 2)) for t in it.combinations(vertices, 3)]
    through = {e: [t for t in triples if e in t and t <= edges] for e in edges}

    @lru_cache(None)
    def count(left):
        if not left:
            return 1
        choices = min(([t for t in through[e] if t <= left] for e in left), key=len)
        return sum(count(left-t) for t in choices)

    require(len(edges) == 48 and count(edges) == 40)


def profile_count(m):
    # Match six opposite sums by a histogram, without constructing points.
    def signatures(a):
        options = []
        for q in m:
            r, s = divmod(q, 3)
            labels = [0, (a-r) % 3, (-a-s) % 3]
            options.append(set(it.permutations(labels)))
        columns = []
        for i, j in PAIRS:
            if a == 2:
                i, j = sorted(set(D)-{i, j})
            columns.append((i, j-(j > i), j, i-(i > j)))
        return Counter(tuple(a*(x[i][u]+x[j][v]) % 3 for i, u, j, v in columns)
                       for x in it.product(*options))

    plus, minus = signatures(1), signatures(2)
    return sum(n*minus[key] for key, n in plus.items())


def parse(data, full=False):
    rows = data.splitlines()
    require(len(rows) == 59 and rows[:2] == [
        "triangles 40", "mixed 288 2448 4464 149904"])
    require(rows[-2:] == ["double 55 11397 239685 57380 9024 453932", "survivors 0 0"])
    modes = [m for m in it.combinations_with_replacement(range(9), 4)
             if not sum(q//3 for q in m) % 3 and not sum(q % 3 for q in m) % 3]
    require(len(modes) == 55)
    totals = Counter()
    for m, row in zip(modes, rows[2:-2]):
        key = "".join(map(str, m))
        fields = row.split()
        require(len(fields) == 7 and fields[:2] == ["profile", key])
        values = list(map(int, fields[2:]))
        require(all(0 <= v < 2**64 for v in values))
        require(values[1] <= 1600*values[0] and values[3] <= values[4])
        if full:
            require(profile_count(m) == values[0])
        totals.update(dict(enumerate(values)))
    require([totals[i] for i in range(5)] == [11397, 239685, 57380, 9024, 453932])


def compiled(mode):
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d) / "four"
        cxx = shlex.split(os.environ.get("CXX", "c++"))
        subprocess.run(cxx+["-std=c++17", "-O3", str(HERE/"four.cpp"), "-o", str(exe)], check=True)
        return subprocess.check_output([str(exe), mode], text=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["test", "verify", "reproduce"])
    mode = parser.parse_args().mode
    saved = LOG.read_text(encoding="ascii")
    parse(saved, full=mode != "test")
    count_geometry()
    if mode == "test":
        for bad in [saved[:-18], saved.replace("profile 0000", "profile 9999"),
                    saved.replace("survivors 0 0", "survivors 1 0")]:
            try:
                parse(bad)
            except ValueError:
                continue
            raise ValueError("accepted corrupt ledger")
        require(compiled("control") == "triangles 40\n")
        print("Four passed the orthogonal-array test and rejected a missing row and corrupted ledgers")
    elif mode == "verify":
        print("Four verified 40 triangle decompositions, 55 profiles, 11397 quartet assignments and ledger totals")
    else:
        require(compiled("enumerate") == saved)
        print("Four passed 9024 exact-cover instances and 4464 mixed cases with no survivors")


if __name__ == "__main__":
    main()
