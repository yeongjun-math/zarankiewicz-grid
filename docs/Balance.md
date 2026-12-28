# Necessary conditions at 89 nonconstant blocks

The [paper](../paper/sections/Balance.tex) proves the degree bound on
a balanced block by hand. Its second result uses the [verifier](../code/Balance/run.py)
to prove that both a balanced block and a block with two to five negatives
are necessary. The assumptions are a homogeneous class on the fixed
symmetric design and a minimum of 89 nonconstant vertices over both sides
and all switches. The calculation does not settle whether such a class
exists or whether retaining 65 blocks always distinguishes classes.

## Reproduction

From the public root, use Python 3.10 or later with the standard library.
All three modes were run with CPython 3.15.3.

```sh
python3 code/Balance/run.py test
python3 code/Balance/run.py verify
python3 code/Balance/run.py reproduce
```

The quick test checks a triangle, an impossible degree sequence, an
opposite side with one edge, and a zero of the first cost function.
It rejects a positive parity coefficient, a negative cost, a short
vector and a Boolean input. Verification and reproduction each rebuild
all lists and cost tables from the parameters and six distinct integer
vectors given in the proof. They take less than a second on the test
machine. Any failed check exits unsuccessfully. The first output line
is shared with the quick test.

```text
Graph and cost tests passed
Negative at degree eleven [1, 0, 0, 0, 0, 0, 2, 4, 5, 5, 2]
Profiles before and after intersection tests 13 11
Odd count bound 42 profiles 2 covered 71
Odd count bound 50 profiles 7 covered 71
Odd count bound 58 profiles 11 covered 71
```

## Scope of enumeration

* At degree eleven with a negative unbalanced block, each multiset of
  zero to ten parameters in the range zero through seven is tested
  against the excess and graph inequalities. Every nonempty survivor
  violates both alternative assumptions considered in the proof.
* For seven edges on two sides, sorted degree tuples suffice because all
  endpoint choices are tried at each insertion. For the degree-one
  test every opposite position is assigned a value independently.
  Identical local outcomes are merged only after checking the list
  inequalities. Two of the thirteen resulting pairs are eliminated by
  the intersection arguments in the paper. The code checks the
  numerical hypotheses of these arguments.
* The maximum parity adjustment across balanced blocks is zero, eight or
  sixteen. In each case the program includes every pair whose adjustment
  is at most that maximum. For each cost it records the minimum at every
  reachable sum after each of eighteen slots. It uses Python integers
  with scale 360360, divisible by all permitted multiplicities. For each
  balanced block count from 19 to 89 a single cost excludes every
  retained pair in the group. A target missing from the table has no
  admissible assignment. This proves all 213 exclusions.
