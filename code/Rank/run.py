"""Audit the trace domain, or regenerate the rank-71 finite proof."""
import itertools as it
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from arithmetic import arithmetic

HERE = Path(__file__).resolve().parent
CERT = HERE.parents[1] / "certificates" / "Rank"
LABELS = tuple(divmod(i, 3) for i in range(9))


def check(condition, why):
    if not condition:
        raise ValueError(why)


def inner(x, y):
    return sum(a * b for a, b in zip(x, y)) % 3


def actions():
    # Generate matrices by their columns, independently of the C++ loop.
    out = {}
    for x, y in it.product(LABELS[1:], repeat=2):
        images = tuple(((a*x[0]+b*y[0]) % 3, (a*x[1]+b*y[1]) % 3)
                       for a, b in LABELS)
        if len(set(images)) == 9:
            out[str(LABELS.index(x)) + str(LABELS.index(y))] = images
    check(len(out) == 48, "wrong number of maps")
    return out


GL = actions()


def zero(seq):
    return all(sum(axis) % 3 == 0 for axis in zip(*seq))


def opposite(seq):
    return any(zero(pair) for pair in it.combinations(set(seq), 2))


def words(n):
    seen = set()
    for w in it.combinations_with_replacement(LABELS[1:], n):
        if not zero(w) or w in seen:
            continue
        if n >= 3 and (len(set(w)) == 1 or opposite(w)):
            continue
        if n >= 5 and max(w.count(a) for a in w) >= n - 2:
            continue
        ids = tuple(LABELS.index(t) for t in w)
        seen.update(tuple(sorted(g[i] for i in ids)) for g in GL.values())
        yield "".join(map(str, ids))


def count_profiles(word):
    q = tuple(LABELS[int(x)] for x in word)
    n = len(word)
    u = {a: tuple((inner(a, b) + 1) % 3 for b in q) for a in LABELS}
    alphabet = [a for a in u if sum(u[a]) <= n and
                (a == (0, 0) or u[a] != (1,) * n)]
    total = 0
    for p in it.combinations_with_replacement(alphabet, 12):
        m = 12 - p.count((0, 0))
        if m < n or not zero(p):
            continue
        if m < 12:
            if n == 2 or opposite(p[-m:]):
                continue
            high = max(p.count(a) for a in p[-m:])
            if high == m or (m >= 5 and high >= m - 2):
                continue
        if any(sum(row) > 12 or row == (1,) * 12
               for row in zip(*(u[a] for a in p))):
            continue
        total += 1
    return total


def audit_trace(n, data):
    counts = {w: count_profiles(w) for w in words(n)}
    expected = {(x, y, k): (counts[y], counts[x])
                for x, y in it.combinations_with_replacement(counts, 2)
                for k, g in GL.items()
                if n != 2 or inner(LABELS[g.index(LABELS[1])], LABELS[1]) == 0}
    size = len(expected)
    for line in data.decode("ascii").splitlines():
        x, y, k, p, q, rounds, joint = line.split()
        check(expected.pop((x, y, k), None) == (int(p), int(q)),
              "extra, duplicate or malformed map entry")
        check(0 <= int(joint) <= int(rounds) <= int(p) + int(q)
              and int(rounds) > 0, "impossible round count")
    check(not expected, "incomplete trace")
    return size


def run(mode, targets):
    arithmetic()
    if mode == "test":
        check(list(words(2)) == ["12"], "two-row words")
        check(inner((1, 2), (1, 1)) == 0, "ternary product")
        data = (CERT / "2.txt").read_bytes()
        check(audit_trace(2, data) == 12, "small trace")
        for bad in [data[:-1].rsplit(b"\n", 1)[0], data + data, b"malformed"]:
            try:
                audit_trace(2, bad)
            except ValueError:
                continue
            raise ValueError("bad trace accepted")
        print("Rank: small trace accepted; truncated, duplicate, malformed rejected")
        return
    size = 0
    with TemporaryDirectory() as d:
        binary = Path(d) / "profiles"
        if mode == "reproduce":
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                            str(HERE / "profiles.cpp"), "-o", str(binary)], check=True)
            check(subprocess.run([str(binary), "9"]).returncode == 2,
                  "bad word length accepted")
        for n in targets:
            data = (CERT / f"{n}.txt").read_bytes()
            size += audit_trace(n, data)
            if mode == "reproduce":
                generated = subprocess.check_output([str(binary), str(n)])
                check(generated == data, f"trace mismatch at length {n}")
    result = "exhausted, no survivor" if mode == "reproduce" else "trace domain verified"
    print(f"Rank: {size} map cases, {result}")


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3) or sys.argv[1] not in ("test", "verify", "reproduce"):
        raise SystemExit("usage: run.py test|verify|reproduce [2..8]")
    targets = range(2, 9)
    if len(sys.argv) == 3:
        if sys.argv[2] not in list("2345678") or sys.argv[1] == "test":
            raise SystemExit("expected length 2 through 8 in verify or reproduce mode")
        targets = [int(sys.argv[2])]
    run(sys.argv[1], targets)
