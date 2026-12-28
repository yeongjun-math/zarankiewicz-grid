# Supplementary checks for partial signings

The section on completion at order seventeen gives hand proofs. The checks
below test parts of the argument using independent finite arithmetic. They
use no proposed set of compatible columns of length 154. In particular
success provides no evidence that such a set of 139 columns exists.

Run from the repository root with Python 3.10 or newer. Only the standard
library is used.

```sh
python3 code/Restore/run.py test
python3 code/Restore/run.py verify
python3 code/Restore/run.py reproduce
```

The test checks a signed matrix of order four and weight three and rejects
a duplicate row, a sign error, a weight error, a Boolean entry and a
truncated row. The two other modes each recompute the short arithmetic
checks. A reference run with CPython 3.15.3 on macOS arm64 took about
0.3 seconds for the full check with a peak child memory footprint of
about 21 MiB. Nothing is cached. Repeating the command starts a fresh run.

## What gets checked

* In the eight-coordinate model for the exceptional root system of rank
  six, all representatives are doubled before calculation. The script
  tests divisibility before unscaling each inner product. For the 36 lines
  the outer-product Gram matrix satisfies `P^2 = 6P + 12J`. This gives the
  spectral bound used for both automatic and conditional extension.
* Without a row of deficiency one, a high row of deficiency `f` contributes
  `f(f-2)` to the budget `2t(t-10)`. Sparse generating-function multiplication
  takes each possible `f` from 3 to 18 once, with every multiplicity from
  zero to the remaining budget divided by its contribution. This covers
  exactly the multisets satisfying the numerical budget. Merged states
  retain their multiplicities, total incidence weight and counts of
  deficiencies three, four and five. The total number of low rows is
  recovered from the weight. The number of numerical profiles is distinct
  from the number of geometric configurations.

| Missing columns | Profiles | Minimum number of low rows |
| ---: | ---: | ---: |
| 10 | 1 | 90 |
| 11 | 1 | 92 |
| 12 | 12 | 84 |
| 13 | 39 | 78 |
| 14 | 92 | 74 |
| 15 | 359 | 60 |

* For a graph on fourteen coordinates with one extra coordinate the checks
  range over all assignments of signs and part memberships for the occupied
  graph positions. The row sum gives the integral last coordinate. The
  inequality for the discriminant of the norm equation leaves two exceptional
  tuples at part difference four and one for the selected deficiency-three
  row at part difference six. The last check uses only the row type invoked
  in that case, as stated in the proof.
* For a prescribed design the program checks congruences on all residues
  modulo 64, the projected-norm bound for seventeen missing columns and
  the exceptional shifts for component sizes six and eleven. The integer
  bounds on shifts come directly from the squared-norm constraint.

All arithmetic is on arbitrary-precision integers. A failed equality or
invalid input terminates with an error. The mathematical scope of the
checks is limited to the subcalculations just listed. In particular,
the sufficient condition in the section on 138 columns does not imply
unconditional extension.
