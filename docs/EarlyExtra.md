# Bounds for layers and checks of the six-cycle identities

The proof uses the finite table for the two numerical comparisons between incidence on consecutive layers and unrestricted rectangle avoidance. Intersecting a family of sets with the two halves obtained by fixing one element gives two smaller incidence boards and at most a matching across them. If there is any inclusion, split on its added element. At least one row omits the element and at least one column contains it. This justifies the positive lower limits in both loops.

Run from the package root with Python 3.10 or later and its standard library.

```sh
python3 code/EarlyExtra/run.py test
python3 code/EarlyExtra/run.py verify
python3 code/EarlyExtra/run.py reproduce
```

The JSON matrix in `certificates/EarlyExtra/bounds.json` is indexed by the two sizes from 0 through 58 in increasing order, rows first. Verification checks dimensions, nonnegative integer entries, zero boundary values, symmetry, domination of every possible split and attainment by at least one split. Transposition exchanges the two terms and the roles of the splitting counts. Thus the tests on one triangle of the symmetric table suffice. All referenced entries have smaller total index. Verification fixes the whole table by induction.

Full reproduction also regenerates the table in increasing order of the sum, using complementary loop indices, and compares every entry. The target entries are 18 at (7,7) and 255 at (58,58). The latter is an upper bound. The recurrence need not be sharp. All calculations use exact integers.

Tests check a small positive table and rejection of six alterations, covering a boundary error, both inequalities on the maximum, a Boolean, a negative entry and a symmetry error. A supplementary check in both test and reproduction modes examines all 4,096 binary boards with three rows and four columns. It counts injective choices directly, detects six-cycles by three distinct pairwise intersections, expands the Gram determinant, and negates every mark in turn. It finds 1,952 admissible boards, 9,192 negations, and 576 nonzero changes. The determinant formulas have separate proofs for all widths.
