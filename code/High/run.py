"""Check integral counts and reconstruct every record for the 58 by 58 bounds."""
import os
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / "certificates" / "High"
KEYS = ("467", "468", "469", "470", "471", "472", "470eq", "471eq")


def require(test, reason):
    if not test:
        raise ValueError(reason)


def validate(line):
    """Structural validation of a single 471 record before the placement test."""
    fields = line.split("|")
    require(len(fields) == 5, "wrong number of fields")
    (m, n), (r, s), q, p, rows = (
        list(map(int, group.split())) for group in fields
    )
    require(7 <= n <= m <= 9 and r == s == 0, "unexpected long counts")
    require(len(rows) == m and all(0 <= v < 1 << n for v in rows), "bad masks")
    require(sum(rows) > 0, "empty graph")
    for group, own, other in ((q, m, n), (p, n, m)):
        require(len(group) % 2 == 0, "unpaired deficit")
        pairs = list(zip(group[0::2], group[1::2]))
        require(sum(group[0::2]) == own - 7, "incorrect total deficit")
        require(pairs == sorted(pairs), "incorrect deficit order")
        for u, b in pairs:
            require(1 <= u <= 2 and 0 <= b <= min(8-u, other), "bad deficit")
    words = [tuple((v >> j) & 1 for j in range(n)) for v in rows]
    for side in (words, list(zip(*words))):
        require(side == sorted(side, key=lambda a: (sum(a), a), reverse=True),
                "incorrect degree or lexicographic order")
    require(m > 7 or any(sum(w) != 3 for w in words + list(zip(*words))),
            "unexpected cubic exception")


def certificates():
    counts = (DATA / "counts.txt").read_text(encoding="ascii").splitlines()
    require(len(counts) == len(KEYS), "missing counts")
    for key, line in zip(KEYS, counts):
        name, *values = line.split()
        require(name == key and len(values) == 7, "wrong case or columns")
        require(all(v.isdecimal() for v in values), "invalid count")
        tail = {"470eq": [3, 0, 0], "471eq": [5, 1, 41]}.get(key, [0, 0, 0])
        require(list(map(int, values[-3:])) == tail, "unexpected survivors")
    records = (DATA / "471.txt").read_text(encoding="ascii").splitlines()
    require(len(records) == len(set(records)) == 41, "missing or repeated graphs")
    for line in records:
        validate(line)
    return counts, records


def local_test():
    """Check the two selected-set inequalities by direct small-board counts."""
    sides = range(3)
    subsets = [set(i for i in sides if mask >> i & 1) for mask in range(8)]
    pairs = tuple(combinations(sides, 2))
    checks = 0
    for board in product(subsets, repeat=3):
        dual = [set(i for i in sides if j in board[i]) for j in sides]
        rect = [(set(a), set(b)) for a in pairs for b in pairs
                if all(j in board[i] for i in a for j in b)]
        cap = max(sum(i in a and j in b for a, b in rect)
                  for i in sides for j in sides)
        for rows, cols in product(subsets, repeat=2):
            base = 0
            support = 0
            cost = 0
            edges = sum(len(board[i] & cols) for i in rows)
            for active, opp, neighbors, transposed in (
                    (rows, cols, board, False), (cols, rows, dual, True)):
                for i in active:
                    # Subtract only losses to other selected vertices.
                    a = sum(i in item[int(transposed)] for item in rect)
                    for j in active - {i}:
                        meet = len(neighbors[i] & neighbors[j])
                        a -= 1-meet+meet*(meet-1)//2
                    base += a
                    if transposed:
                        continue
                    z = len(neighbors[i] & opp)
                    f = sum(max(0, cap+2-z-len(dual[j] & active))
                            for j in neighbors[i] & opp)
                    cost += max(f, cap*z-2*a, cap*z-z*(z-1)//2-a,
                                a+1-len(active)-z*(z-1)//2)
                support += sum(bool(neighbors[i] & neighbors[j] & opp)
                               for i, j in combinations(active, 2))
            missing = sum(max(0, 2-len(a & rows)-len(b & cols)) for a, b in rect)
            M = base - 2*len(rect)
            require(M+missing <= support, "support inequality failed")
            require(cost <= cap*edges-2*M, "mixed cost inequality failed")
            checks += 1
    return checks


def test():
    certificates()
    for bad in ("", "7 7 | 0 0 | | | 128 0 0 0 0 0 0",
                "7 7 | 0 0 | | | 0 0 0 0 0 0 0", "8 7 | 0 0 | 1 | | 1 0"):
        try:
            validate(bad)
        except ValueError:
            continue
        raise ValueError("malformed record was accepted")
    print(f"High tests passed for {local_test()} board and subset choices and four invalid records")


def compute(mode):
    counts, records = certificates()
    opt = "-O3" if mode == "reproduce" else "-O2"
    with tempfile.TemporaryDirectory() as tmp:
        program = str(Path(tmp) / "check")
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", opt, "-Wall",
                        "-Wextra", "-Wpedantic", str(HERE / "check.cpp"),
                        "-o", program], check=True)
        invalid = subprocess.run([program, "invalid"], capture_output=True)
        require(invalid.returncode == 2 and not invalid.stdout, "bad CLI argument accepted")
        for key, expected in zip(KEYS, counts):
            result = subprocess.run([program, key], text=True, capture_output=True,
                                    encoding="ascii", check=True)
            output = result.stdout.splitlines()
            require(output and output[-1] == expected, f"count mismatch for {key}")
            require(output[:-1] == (records if key == "471eq" else []),
                    f"unexpected graph output for {key}")
            print("High", expected)


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in {"test", "verify", "reproduce"}:
        raise SystemExit("usage: python3 code/High/run.py test|verify|reproduce")
    if sys.argv[1] != "verify":
        test()
    if sys.argv[1] != "test":
        compute(sys.argv[1])
