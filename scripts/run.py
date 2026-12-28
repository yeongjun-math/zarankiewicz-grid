"""Run all experiment modules in isolation, or selected names in order."""
from pathlib import Path
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
import time
import os

root = Path(__file__).resolve().parents[1]
if sys.version_info < (3, 10) or not __debug__ or os.getenv("PYTHONOPTIMIZE"):
    raise SystemExit("Use Python 3.10+ with assertions enabled.")
if len(sys.argv) < 2 or sys.argv[1] not in ("test", "verify", "reproduce"):
    raise SystemExit("Specify test, verify, or reproduce, then optional module names.")
mode = sys.argv[1]
modules = (root / "scripts" / "modules.txt").read_text().split()
chosen = sys.argv[2:] or modules
if not chosen or set(chosen)-set(modules) or len(set(chosen)) != len(chosen):
    raise SystemExit("Choose distinct names from scripts/modules.txt.")
workers = int(os.environ.get("GRID_WORKERS", "1"))
if not 1 <= workers <= 4:
    raise SystemExit("Choose one to four module workers.")


def execute(name):
    start = time.monotonic()
    if workers == 1:
        print(f"== {name} / {mode} ==", flush=True)
    proc = subprocess.run([sys.executable, "-B", f"code/{name}/run.py", mode],
                          cwd=root, env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"),
                          stdout=subprocess.PIPE if workers > 1 else None,
                          stderr=subprocess.STDOUT)
    return name, proc, time.monotonic()-start


def report(result):
    name, proc, elapsed = result
    if workers > 1:
        print(f"== {name} / {mode} ==", flush=True)
        sys.stdout.buffer.write(proc.stdout)
        sys.stdout.buffer.flush()
    if proc.returncode:
        raise SystemExit(f"Stopped at {name} (exit {proc.returncode}).")
    print(f"{name} passed in {elapsed:.2f} s", flush=True)


if workers == 1:
    for name in chosen:
        report(execute(name))
else:
    from concurrent.futures import as_completed
    queue = sorted(chosen, key=lambda n: {"Latin":0, "Eq":1, "FortyNine":2}.get(n, 3))
    print(f"Running {len(queue)} modules with {workers} workers.", flush=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for future in as_completed([pool.submit(execute,n) for n in queue]):
            report(future.result())
print(f"{len(chosen)} modules passed {mode}.")
if "Cyclic" in chosen:
    print("The exhaustive 63-orbit search is separate. See make full.")
