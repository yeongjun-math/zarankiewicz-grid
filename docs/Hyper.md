# Reconstruction from dense triple systems

All results in this part have mathematical proofs. The executable checks
finite certificates and illustrates the recognition algorithm. No search
over all orders, all hypergraphs, or all possible omissions is claimed.

Use Python 3.10 or later with the standard library, from the repository root.

```sh
python3 code/Hyper/run.py test
python3 code/Hyper/run.py verify
python3 code/Hyper/run.py reproduce
```

A trial with Python 3.15.3 on Apple silicon took about 0.1 seconds for
each short mode and 11 seconds for full reproduction, with peak resident
memory about 22 MiB. The full run includes both shorter modes. No compiled
extension, network access or persistent state is used. Rerunning a mode
starts it from the beginning.

## Exact checks

* The test mode checks two reconstructions, including a noncollinear
  omission at order five. It also requires rejection of a repeated point,
  duplicate triple up to order, out-of-range label, short row, Boolean
  label, floating-point label and excessive codegree deficit.
* The verification mode reads `certificates/Hyper/eleven.txt`. The 35
  whitespace-separated tokens are **nonedges**, each containing three
  increasing digits in base eleven with A representing ten. All other
  triples on these eleven points are edges. The verifier counts all 55
  pair degrees, tests all 2,772 choices of a link and five vertices,
  and finds the chromatic number of each link. A vertex has at most two
  non-neighbours other than itself, so every independent colour class
  has size at most three. The recursion assigns the least unassigned
  point to every possible such class in turn and memoizes the remaining
  set. Each step removes at least one point. The first link requires
  five colours, ruling out embedding. Rejection by trace recognition
  is checked separately.
* Verification also constructs both 29-point graphs from the seven
  cliques and joins described in the report. It tests all triples,
  checks that no independent triple can be enlarged, and compares
  the degree patterns on the closed neighbourhoods of size twelve.
  The independent triple counts are 627 and 580. These local checks
  accompany the structural proof for all 149-vertex links. The final
  arithmetic check evaluates the conditional maxima at order twelve.
* Full reproduction generates planes from affine coordinates and one
  line at infinity. It uses prime arithmetic at orders 2, 3, 5 and 7
  and binary polynomial arithmetic at 4 and 8. The moduli are
  X² + X + 1 and X³ + X + 1 respectively. Both lack a binary root,
  which suffices in degrees two and three. In the latter fields addition
  is exclusive-or, with reduction by the modulus after each shift in
  multiplication. Every generated plane is checked for pair and line
  incidences. All point deletions with 0 ≤ b < q are tested for q ≤ 4.
  For q = 5, 7 and 8 the first b points and the prefixes of the sequence
  qt + (t² mod q) are used, with duplicate sets removed. The resulting
  numbers of examples are 8, 92, 1,562, 8, 12 and 14, totalling 1,696.

## Recognizing a given system

The function `recover(q, v, missing)` takes the order, the number of
observed points and a sequence of nonedge triples on labels 0 through
v − 1. Each row must be a list or tuple of three distinct integers.
The function requires q ≥ 2, 0 ≤ q² + q + 1 − v < q and the pair bound
of the report at **every** pair. The positive-codegree lemma justifies
that last check under the hypotheses of the theorem. Invalid inputs
raise `ValueError`. Within the specified domain a failed trace or plane
check also raises `ValueError`, signifying that no embedding exists.

The traces are computed by the singleton-intersection formula in the
link criterion. After checking that both endpoints occur and that
there are exactly q² + q + 1 distinct traces, the function repeatedly
adjoins the next label on a size-q line and all lines currently
disjoint from it. It checks all point-pair counts, line sizes and
line intersections in the result. Every original trace must be
contained in the nonedge set of each of its pairs. This last check
certifies that all observed edges survive as noncollinear triples.
On success the return value consists of the trace family and the
completed line list. The reproduction tests compare the trace family
itself with the one from the original plane.

All checks use exact integer and set operations. The loops range over
finite input sets or add one missing point per step. The examples use
no symmetry reductions. The numerical calculations do not approximate
ranks or use machine-word truncation.
