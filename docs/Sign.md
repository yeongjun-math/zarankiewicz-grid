# Finite checks for signed biplanes of block size 18

The proof in [the signed biplane section](../paper/sections/Sign.tex)
reduces three assertions to finite arithmetic. The [program](../code/Sign/run.py)
checks those reductions using the [integer coefficient vectors](../certificates/Sign/weights.json).
It also checks two short numerical bounds used in the hand proofs. The inputs
are inequalities and their parameters. No incidence matrix of order 154 or
regular board of order 308 is assumed to exist.

## Running the checks

Run from the root of this distribution using Python 3.10 or newer.
Only the standard library is used.

```sh
python3 code/Sign/run.py test
python3 code/Sign/run.py verify
python3 code/Sign/run.py reproduce
```

The test checks small sample distributions, partitions and degree lists.
Four negative tests check the sign restriction, a negative cost, a Boolean
entry and an incorrect vector length. Both longer commands recompute all
finite tables from the integer parameters, including every cost comparison.
They use the same vectors as witnesses. Finding new vectors is unnecessary.
A missing case, malformed input or failed comparison gives a nonzero exit.
Re-running starts from the beginning. The complete check took about
1.2 seconds with a peak memory footprint of about 18 MiB on macOS arm64
with CPython 3.15.3.

Expected output of either full command follows. The first line alone
is the expected test output.

```text
Small positive checks and four malformed witnesses passed
Unbalanced multiplicity lists 4
Repair bound pairs with m >= 24 3575
Higher-degree tests 8610 4332
Cycle lists 33 A16 8113452593832873673/427171860298074650 lifting maxima [162, 180, 198, 216, 218, 204]
Balanced local tuples [0, 0, 0, 0, 1, 8, 9, 1, 5] profiles 13
Cost certificates 20 parameters 286
```

## Reading the checks

* **Restriction to one side.** The proof supposes the minimum number of
  nonconstant vertices on either side is at most 88 after switching.
  The program generates degree multisets on nine positions by adding
  endpoints of successive edges. Sorting forgets vertex labels.
  The incidence inequalities for the largest degrees keep all simple
  graphs. At an entry of degree one, the opposite degrees bound the
  available types of companions. Assigning one type or none at each such
  position and testing the resulting counts gives the nine tuple counts.
  Filtering the two sides against each other leaves 13 profiles at six
  edges. These profiles may include assignments that no design realizes.

  Each certificate vector gives five coefficients of the cost function
  in the balanced case. For each row of the six-case table the verifier
  checks its signs and nonnegativity at every integer from minus ten
  through eight. For each allowed profile it takes the minimum total cost
  over its 18 positions at each reachable sum. It multiplies by 360360
  before division to keep the calculation integral. At a given number of
  balanced blocks, at least one vector must work for every profile, either
  by strict inequality or by unreachability of the prescribed sum. The
  six cases cover 70, 14, 24, 38, 70 and 70 parameter values respectively.
  The resulting injectivity on 66 retained blocks distinguishes global
  switching classes. It gives no extension test for arbitrary partial signs.

* **Higher local degree.** For even weight from 382 through 408 the
  program doubles the first excess and quadruples the lower bound on the
  second excess, testing 8610 half-integer choices. For even weight from
  410 through 442 it tests 4332 triples left by the moment bound. In each
  direction the minimum is taken independently over the five choices of
  the integer parameter, after multiplying by three. The resulting weight
  bound 444 applies to a homogeneous representative with maximum negative
  degree between four and nine.

* **Dimension and local witnesses.** The program generates all 33
  nondecreasing lists summing to 18 with parts at least three. It partitions
  labelled indices by inserting the next index into an existing part or
  into a new last part. Repeated lengths still have distinct indices.
  Counting samples that preserve each partition gives exact rational
  expectations. The fraction shown above is less than 19. The six maxima
  are the bounds on the lifting cost multiplied by 18, grouped by the
  number of cycles. These checks support the dimension bound 17 and the
  odd witness bound of 765 faces. The paper proves the required geometric
  reductions, including the choice of reference block.

* **Supplementary arithmetic.** The first two counts in the full run
  check the possible unbalanced multiplicities and the large parameter
  range in the correction argument for a uniform target with at most 44
  square errors. The proofs of those two steps can also be followed by hand.

