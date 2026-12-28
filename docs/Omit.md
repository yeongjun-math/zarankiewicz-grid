# Recovering omitted lines

The section *Omitting lines in six parallel classes* proves the deletion lemma by hand. Its 63-line determination theorem and counting corollary use the independent determination theorem for three specified lines in the preceding affine-plane section. Run that section's checks as well when reproducing the combined conclusions. The computations here are cross-checks of the deletion argument, including the optional conditional 62-line result.

From the repository root run the following with Python 3.10 or later. All dependencies are in the standard library.

```sh
python3 code/Omit/run.py test
python3 code/Omit/run.py verify
python3 code/Omit/run.py reproduce
```

- The tests recover the ordinary labelled plane of order seven from six classes with two omissions each and three further lines. A second valid input leaves a specified point isolated in every residual graph. It must stall. Six malformed records and a nonbipartite graph are rejected.
- Verification recomputes the exact fractions and integers in `certificates/Omit/bounds.json`. This includes the minimum boundary sums for the four nonempty intersections of crossing cuts, both bounds on failure, the count of distinct inputs, the two thresholds for rigid triples, and the moment coefficients. It checks all 21 cycle types without fixed points on twelve symbols against all 792 five-subsets. Cycle types suffice because conjugation simply permutes these subsets.
- Full reproduction also checks 100 deterministic erasure examples at each of orders 7, 9, 11 and 13. The recovered counts in this order are 97, 99, 98 and 99. Each remaining case stalls. Every successful recovery must agree with the known six classes. The order-nine field uses the irreducible polynomial `x^2+1` over the field of order three, where the squares are 0 and 1. Other orders use prime fields. All arithmetic uses Python integers or rational numbers. No statistical inference is drawn from the examples.

The full check took about two seconds with Python 3.15.3 on Apple silicon. The supplied checks use small lists, with at most 792 five-subsets and one control plane at a time. No checkpoints are needed. The optional search on arbitrary user inputs has no similar speed guarantee.

## Input and interpretation

The callable `completions(12, lines)` accepts 63 lines, each an iterable of twelve distinct integers from 0 through 143. Provide six groups of ten parallel lines and three lines of one other direction in any order. The code checks raw sizes, labels, multiplicities, parallelism and cross intersections. It uses disjointness to recover the grouping.

During restoration it combines graph components, reversing the two colours in a component whenever necessary to satisfy an edge. Once a graph is connected, its colour classes force the missing pair. An impossible intersection, inconsistent colouring or invalid input raises `ValueError`. A return of `None` means the local rule stalled and gives no exclusion. A list gives the completions on the supplied point labels. The list may be empty. No nonempty order-twelve example is presumed.

The list search after restoration uses all transversals of the first six classes, all exact covers for the remaining part of the seventh class, and the seven-class transversal result proved in the report. Each selected point or line reduces the number still needed. The only pruning is rejection of repeated incidences, intersecting choices, and failed plane axioms. No search for a plane from scratch is part of these checks. The test with order seven uses the same final criterion because points on a transversal of seven classes must be joined by the one remaining direction in any completion.

