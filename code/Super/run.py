"""Check both finite intervals of the general rectangle bound."""
from argparse import ArgumentParser
import os
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / 'certificates' / 'Super'
COUNTS = {
    7: (111758, 102935, 129754, 121424, 151636, 144247, 178405, 171590,
        210235, 204320, 247906),
    8: (4053200, 4530467, 5036702, 5574280, 6148155, 6762311, 7422259,
        8126711, 8876523),
}


def check(g, content):
    lines = content.decode("ascii").splitlines()
    prefix = "E" if g == 7 else "b"
    totals = COUNTS[g]
    n = len(totals)
    orders = range(65, 128) if g == 7 else range(115, 256)
    fields = ["k"] + [prefix + str(j) for j in range(n)] + ["survivors"]
    if len(lines) != 1 + len(orders) or lines[0] != ",".join(fields):
        raise ValueError("Wrong header or row count")
    expected = [0]*n
    for k, line in zip(orders, lines[1:]):
        row = line.split(",")
        if (len(row) != n+2 or row[0] != str(k) or row[-1] != "0"
                or any(not x.isdecimal() or str(int(x)) != x for x in row)):
            raise ValueError("Invalid order, tally or survivor field")
        for pos, x in enumerate(row[1:-1]):
            expected[pos] += int(x)
    if tuple(expected) != totals:
        raise ValueError("Tally mismatch")
    return lines[1:]


def test_rejection(g, content):
    lines = content.splitlines()
    for bad in [lines[1:], lines[:-1], [*lines[:2], *lines[1:]],
                [*lines[:2], lines[1], *lines[3:]],
                [*lines[:-1], lines[-1][:-1]+b"1"],
                [*lines[:-1], lines[-1].replace(b",", b",0", 1)]]:
        try:
            check(g, b"\n".join(bad))
        except ValueError:
            continue
        raise RuntimeError("Accepted a corrupted certificate")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("task", choices=("test", "verify", "reproduce"))
    args = p.parse_args()
    if args.task == "reproduce":
        import sys
        sys.dont_write_bytecode = True
        from samples import verify_samples
    with TemporaryDirectory(prefix="rectangles-") as tmp:
        binary = Path(tmp) / "sieve"
        subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++17",
                        "-O2", str(HERE / "sieve.cpp"), "-o", str(binary)], check=True)
        if args.task in ("test", "reproduce"):
            subprocess.run([str(binary), "test"], check=True)
            if subprocess.run([str(binary), "9"], check=False).returncode != 2:
                raise RuntimeError("Invalid stage accepted")
        for g in (7, 8):
            content = (DATA / f"g{g}.csv").read_bytes()
            expected = check(g, content)
            if args.task in ("test", "reproduce"):
                test_rejection(g, content)
                print(f"Excess {g}: certificate format and negative tests passed")
            if args.task == "reproduce":
                verify_samples(g, expected)
            if args.task != "test":
                got = subprocess.check_output([str(binary), str(g)]).decode("ascii")
                if got.splitlines() != expected:
                    raise RuntimeError("Regenerated table differs from certificate")
                print(f"Excess {g}: {len(expected)} orders, {sum(COUNTS[g])} profiles, "
                      "no survivors")


if __name__ == "__main__":
    main()
