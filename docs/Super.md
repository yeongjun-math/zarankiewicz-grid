# General-order supersaturation

The section “Supersaturation at general orders” gives the mathematical reduction. The programs handle only the remaining finite intervals in its theorem “Finite extension”. In particular, they do not test whether a regular admissible board or a projective plane exists. The lower bounds assume the absence of a regular admissible board. Equality uses the additional hypothesis of a plane.

Run the following in the root of the extracted repository with Python 3.10 or later and a C++17 compiler.

```sh
python3 code/Super/run.py test
python3 code/Super/run.py verify
python3 code/Super/run.py reproduce
```

The runner compiles a temporary executable with `c++ -std=c++17 -O2`. Set `CXX` to choose the compiler. No external packages or persistent cache are needed. On an Apple arm64 machine using Apple clang 21.0.0 and Python 3.15.3, representative times including compilation were 4, 10 and 13 seconds respectively, with peak process memory about 100 MB including compilation. Allow 256 MB and a writable temporary directory. Restart the same command after an interruption. No step requires a long search or checkpoint.

## Reproduction and checks

* The test command checks 9,017 feasible weighted incidence patterns from all three-by-three rectangle-free matrices with point deficits one to three, omitting the trivial case of a maximum vacancy cap below two. It checks two impossible samples, rejects an invalid stage and tests malformed, duplicated, missing and corrupted certificate records.
* Verification runs the complete C++ search at both excesses. Every row is compared with the recorded certificate, including the count entering the last loop and a zero survivor count. The runner checks integer fields, group totals, row order and all required orders. A failed exclusion raises an error and prevents a successful run.
* Full reproduction adds the small and negative tests and an independent Python calculation for the first and last groups of the first and last orders of each interval. This second calculation uses integer square roots, explicit sorting and enumeration by the number of deficit-two lines. The C++ proof uses binary search, three constant bands of weights and enumeration by the number of lines of deficit at least three.

In `certificates/Super/g7.csv`, columns E0 through E10 correspond to the exact number of deficient lines participating in rectangles. In `certificates/Super/g8.csv`, columns b0 through b8 correspond to the ceiling of half this count. The first column is k, one more than the plane order parameter. Both certificates count integer profiles after the preliminary bound on deficit-one lines. They are comparison data for recomputation. Neither table alone proves coverage.

| Excess | k interval | Number of profiles | Surviving profiles |
|---|---|---:|---:|
| 7 | 65–127 | 1,774,210 | 0 |
| 8 | 115–255 | 56,530,608 | 0 |

The finite tests use both axes of the incidence inequality and both slope bounds. A profile with the wrong gap for applying a higher-deficit bound causes immediate failure if it passes the preliminary test. There are no input arrays, random choices, floating-point operations or symmetry reductions beyond the transpose justified in the proof. No claim is made that these thresholds are optimal.
