# Checking equality on the 58 by 58 board

The section *Equality in the four-cycle bounds* uses the graph records from the finite test of the preceding local rectangle bounds. The empty graph and every cubic graph of size seven per class are treated by hand. The remaining 41 records for 471 marks have total degree nine at every long vertex.

From the repository root run

```sh
python3 code/Eq/run.py test
python3 code/High/run.py reproduce
python3 code/Eq/run.py verify
python3 code/Eq/run.py reproduce
```

Python 3.10 or later suffices for the placement step. No external modules are used. The preceding graph generator needs a C++17 compiler, as described in [the generator notes](High.md). The placement step took about 0.3 seconds and used approximately 18 MiB peak process memory in a local CPython 3.15.3 run on Apple silicon. There is no persistent state or long-running stage in the placement step.

The test command recomputes the two quadratic slack tables and isolated-component minima of the embedded equality proof. It also checks a star, rejects malformed and duplicate records, and verifies the rectangle-loss formula directly for each common-neighbour count between zero and nine, every number of selected neighbours, and both row-selection states. Both verification and reproduction recompute all placements and compare the result with [the reference counts](../certificates/Eq/placements.txt). Reproduction of the graph input is a separate step. The generator compares every generated line with [the graph records](../certificates/High/471.txt).

Each input line contains five groups separated by vertical bars. They give the numbers of long rows and columns, their two total excesses above nine, the deficient row and column profiles in pairs of deficit and long-neighbour count, and one integer mask per long row. Column indices start at bit zero. This checker requires both excesses to vanish. In particular it does not silently treat an unexamined degree as nine.

1. Enumerate a labelled subset of the prescribed size for each entry of a deficient profile. Empty profiles have one possible assignment. Each assignment is tested against the deletion inequality of the placement lemma, independently in both orientations.
2. Pair every remaining row assignment with every remaining column assignment. For each row assignment a bit set records compatible column assignments. Intersect these sets with the choices satisfying each of the selected support bounds in the proof. The same assignment must survive every bound.
3. The deletion test rules out 12 records. The selected support tests rule out 28 more. The only remaining graph has five edges with a common column, eight long rows, seven long columns and just one deficient row, with deficit one and six long neighbours. Any other surviving shape raises an error.

All arithmetic uses arbitrary-precision integers. The loops are over finite sets of vertices, subsets and recorded graphs. There is no sampling and no identification of equal-profile vertices at the placement stage. The exclusion of the final star and of the cubic graphs is in the report. These computations enumerate necessary conditions and do not count minimizers up to isomorphism.

## Necessary conditions for 48 rectangles at 472 marks

Proposition 17.10 is an intermediate conditional result. It says that if 472 marks give exactly 48 rectangles, both sums of positive deficits below eight are at most two and the number of edges of the long graph is between 10 and 28. The [middle enumeration](FortyNine.md) and the six final arguments of Proposition 17.13 then exclude 48.

The test command also rejects four deliberately damaged copies of the [exterior records](../certificates/Eq/range.txt). The verify command parses this file and checks its totals, length, absence of duplicate lines and the star property for every record. It does not regenerate this larger search. Use the reproduce command above to regenerate the file. It compiles [the conditional test](../code/Eq/range.cpp) with the compiler named by `CXX`, defaulting to `c++`, and the flags `-std=c++17 -O3 -Wall -Wextra -Wpedantic`. The executable takes no arguments. Its complete output must match the supplied file. It uses the same record format as the 471-mark test with mark excess eight over the eight-regular board, so the long counts are eight plus the respective positive deficits when both extra-degree sums vanish.

The conditional test specializes the degree enumeration in the companion 58 by 58 verifier to a load cap of five and eleven possible long vertices on each side. A zero-edge graph has already been excluded by hand. The program skips joins satisfying the proposed conclusion and tests all others. The extra pruning rules are the common-visit inequality and monotone lower bound on repeated pairs in the proof. No graph inside the stated range with admissible deficit sums is enumerated. All 17 exterior records are stars and the report rules them out by counting.

The final line gives counts in order of base parameters, joins, pairs after the exterior and degree tests, completed graphs before the last projections and surviving records. All five counters are checked 64-bit unsigned integers. Costs and 11-bit masks fit in signed integers of at least 32 bits. No floating point is used. A full computation with Apple Clang 21 took about 46 CPU seconds for the standalone conditional test. Allow several minutes on a busy system. The entire run can be restarted with the same command and leaves no build directory.
