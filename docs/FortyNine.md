# Excluding 48 rectangles and checking 19 minimizers

Theorem 16.6 proves that the minimum for 472 marks on a 58 by 58 board is 49. Proposition 17.13 handles the final exclusion. Corollary 17.14 gives a lower bound of 19 on the number of isomorphism classes, allowing independent row and column permutations and transposition. The total number is unknown.

## Commands

Use the repository root, Python 3.10 or later and an ordinary Clang or GCC C++17 compiler with population count and trailing-zero builtins. The runner uses -O3 and assertions. Use the default c++ or set CXX to an executable name.

~~~sh
make test ONLY=FortyNine
make verify ONLY=FortyNine
make reproduce ONLY=FortyNine
make reproduce ONLY="Rect Trees High Eq FortyNine"
~~~

The first command checks the [19 binary matrices](../certificates/FortyNine/boards.txt). Each identifier is followed by 58 binary rows. Both intersection histograms count 1,653 unordered pairs and yield 49 rectangles. An independent count visits each column pair in each row, recording the earlier rows that contain it. It matches all [931 coordinate quadruples](../certificates/FortyNine/rectangles.csv), with increasing zero-based row and column indices. Compare [the histogram pairs](../certificates/FortyNine/profiles.txt), indexed from zero with trailing zeros suppressed. Every unordered pair is different.

Verification also runs the complete placement filter on the [stored middle graphs](../certificates/FortyNine/graphs.txt) and matches the [terminal hypotheses](../certificates/FortyNine/leaves.txt). It accepts the supplied graph list as input. Reproduction generates the list from first principles. The fourth command includes the earlier numerical and structural checks used in the reduction.

## From a board to the six cases

* The numerical lower bound of 48 follows from the first three exclusions of [High](High.md) and the preceding numerical bounds. The separate classification at 471 marks in Theorem 17.8 forces load at most five in a putative 48-rectangle board. The [exterior calculation](Eq.md) and the hand proofs in Section 17 restrict h to 10 through 28. Here h counts marks between vertices of degree at least nine.
* [reduction.cpp](../code/FortyNine/reduction.cpp) enumerates deficit multisets and two ordered degree lists. The reduction starts at 1,864 parameter sets. Seven of 1,205,181 initial records have h zero. The stronger deletion tests leave 285,462 middle records. The other ranges in this generator give diagnostic counts. Proposition 17.10 covers those ranges independently.
* Each middle line contains m, n, V, U, I, J, w, h, two increasing degree words (A denotes zero) and two deficit lists starting with X. Each successive pair of digits in a list gives a positive deficit and a number of long neighbours. At equal deficits the runner checks that the transposed record exists. Ordering the two axis signatures retains 182,755 records.
* [third.cpp](../code/FortyNine/third.cpp) chooses row masks of the prescribed sizes, breaking ties in equal-degree classes. It uses 45 pair bits at most, stores every positive-degree row separately and applies the loss, credit and selection bounds of Proposition 17.13. The graph file adds a comma-terminated list of row masks, least significant bit first. The working orientation can change. A complete run visits 1,213,160,656 nodes, tests 41,277,106 leaves and keeps 2,107 records. Sorted comparison retains multiplicities. File order is used only for terminal references.
* [placements.cpp](../code/FortyNine/placements.cpp) enumerates all labelled deficient footprints and excess allocations. The deletion tests, loss inequalities, vertex credits and support tests leave 179 placements on 13 records. The order statistics printed as diagnostics do not restrict this test. The function classify checks the hypotheses of the six hand arguments. The program does not derive the contradictions.

| Case | Graph record, counted from one | Multiplicity | Final argument |
|---|---|---:|---|
| 10A | 11 | 6 | A column needs six participations and has at most five |
| 10B | 132 | 100 | One repeated pair would have to account for three |
| 11 | 138 | 63 | A third common neighbour would force 17 participations instead of 16. Without it the isolated sum is odd |
| 21 | 1 | 1 | No partner remains for the isolated row |
| 24 | 2–9 | 8 | A short row must and cannot meet two long columns |
| 26 | 10 | 1 | A row needs at least seven participations and has at most six |

## Independent checks and scope

The [first](../certificates/FortyNine/first.txt) and [second](../certificates/FortyNine/second.txt) lists are ancillary archived graph outputs of two earlier searches. The driver rechecks placements on both lists and directly tries every labelled graph for h equal to 10, 11 and 12 from the regenerated profiles. The [707 auxiliary inputs](../certificates/FortyNine/direct.txt) specify the line numbers within each of those three values of h. The driver matches their full multiset against the generated profiles before using this numbering. It compares the [complete diagnostics](../certificates/FortyNine/checks.txt). The two archived lists contain 1,522 and 1,545 records. Each yields 174 placements on eight records. The independently regenerated list has five additional records of case 24. The same argument applies to every cubic graph meeting the stated hypotheses.

The earlier graph generators are unnecessary for the proof and are not rerun by this module. All middle graph generation needed for the proof is included in standard reproduction. The separate 63-orbit full search concerns a different result. Temporary files are isolated and removed on exit. Allow 1 GiB of memory and scratch space for this module, and several minutes for reconstruction on a recent workstation. A failed check stops the calculation. Restart the module from its first step.

