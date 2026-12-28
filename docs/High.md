# Reconstructing the upper end of the 58 by 58 interval

The sections on local rectangle counts and equality in the four-cycle bounds
give the mathematical reduction. Each input case specifies a rectangle
cap, a cap on the number through one mark, and an upper bound on the sum
of positive deficits on each axis.

| Key | Marks | Rectangles | Per mark | Deficit sum |
|---|---:|---:|---:|---:|
| 467 | 467 | 19 | 3 | 4 |
| 468 | 468 | 24 | 4 | 3 |
| 469 | 469 | 29 | 4 | 3 |
| 470 | 470 | 35 | 5 | 3 |
| 471 | 471 | 41 | 5 | 3 |
| 472 | 472 | 47 | 5 | 2 |
| 470eq | 470 | 36 | 6 | 3 |
| 471eq | 471 | 42 | 5 | 3 |

The first three cases cross-check hand proofs. At 467 the per-mark cap
uses the lower bound at 466. With rectangle cap 19 the deletion budget
is 27, while five units of deficit in at most five rows would require at
least 30. The paper gives the remaining bounds. The last run treats the
case of maximum load at most five. The equality section handles marks of
load six separately. No case assumes an embedding in a particular plane.

## Running

From the reproduction root use Python 3.10 or later and a C++17 compiler.

```sh
python3 code/High/run.py test
python3 code/High/run.py verify
python3 code/High/run.py reproduce
```

Tests check the record structure, reject four malformed records and
compare both selected-set inequalities with direct rectangle counts on
all 512 three-by-three boards with all 64 pairs of selected sets each.
The baseline is actual participation minus the losses to the other
selected vertices.

Verification compiles at optimization level 2 and regenerates all eight
cases. Reproduction runs the small tests and all cases at optimization
level 3. Both modes check rejection of an invalid argument, then compare
every count and graph record against the expected files. To override
`c++`, set `CXX` to a compiler executable. The executable goes in a
temporary directory. No external data or packages are used.

For individual cases in a scratch copy use the exact key, for example

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic code/High/check.cpp -o check
./check 472
./check 471eq
```

Each case is independent. On arm64 macOS with Python 3.15.3 and Apple
clang 21 the runs took about 0.7 seconds for tests, 4.9 seconds for
verification and 5.5 seconds for reproduction, including compilation.
The largest resident size reported for child processes was under
120 MiB. Allow at least 256 MiB for the compiler. Timings vary by system.

## Interpreting the files

In `certificates/High/counts.txt` the columns are the case key, base
inputs, joined degree lists, pairs after suffix tests, completed graphs
passing full-axis costs, zero-edge exceptions, cubic exceptions and
remaining graph records. The final three counts vanish in every lower
bound run. Graph records describe only the long vertices. The symmetry
test preserves at least one representative and may keep multiple
representatives of an isomorphism class.

In `certificates/High/471.txt` the five fields, separated by vertical
bars, are the two long counts, the two excess sums above nine, the
row list of deficit and long-neighbor count pairs, its column counterpart,
and one row mask per long row. Empty fields denote empty lists. Bit zero
encodes the first column, bit one the second and so on. The 41 records
require the separate placement and equality arguments in the report.
The counts alone do not certify completeness. Regeneration supplies that
check. To exclude 48 rectangles at 472 marks, continue with [Eq](Eq.md)
and [FortyNine](FortyNine.md). Those steps use the full 471-mark classification.

## Correspondence with the proof

- `catalogs` and `Losses` build the deficit lists and deletion charges.
- `Axis::generate` enumerates nonincreasing degrees with minimum reduced
  costs stored by partial sums. `Axis::overlap` tests both deficient rows
  whenever exactly two occur.
- `Axis::suffixes` applies capacity, support and mixed costs in both
  orientations before any graph is built.
- `Graphs::rows` chooses all submasks of optional columns plus the forced
  columns. Sorting is confined to equal degrees. Each column sum is
  checked at a leaf and both full-axis cost bounds must hold.
- `Graphs::evaluate` tests all suffix pairs using true common neighbors
  and the projected costs. Remaining graphs precede the count line.

All arithmetic is integral. Tables have at most eleven prefix lengths,
ten sums of extra degree and 29 sums of weighted deficits. Masks are
nonnegative and use at most ten bits. A guard prevents 64-bit counter
wrap. Every recursion advances a vertex or spends at least one deficit
unit. The computation relies on the implementation and ordinary compiler
correctness. No formal verification is claimed.
