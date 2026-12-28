# Rectangles above a plane and five disjoint rectangles

The proof section is `paper/sections/Trees.tex`. The load theorem, the greedy construction, the three-rectangle exclusion and the long-row reduction are mathematical arguments. Two exhaustive searches support the order-two table and the small-order five-rectangle exclusion.

## Commands

Run from the repository root with Python 3.10 or newer. Full reproduction also requires a C++17 compiler supporting the GCC or Clang integer bit-count and trailing-zero builtins. Set `CXX` to the compiler executable to override `c++`. Scripts use only the Python standard library and temporary executables.

```sh
python3 code/Trees/run.py test
python3 code/Trees/run.py verify
python3 code/Trees/run.py reproduce
```

The test checks a tiny positive example, the witnesses, the greedy intervals and five intentionally corrupted inputs. Verification also constructs independent endpoint patterns, counts orientation orbits by Burnside's lemma and checks the final contradiction. These quick checks do not prove the two exhaustive lower bounds by themselves. Full reproduction compiles and runs both searches with `-O3 -std=c++17`, and compares their entire outputs. A mismatch returns a nonzero exit code. A typical run with Python 3.15.3 and Apple Clang 21.0.0 on ARM64 macOS took under one second for verification and about 13 seconds for full reproduction including compilation under concurrent load. Reported peak resident memory for the two executables alone was about 2 MiB and 15 MiB, respectively. Allow additional memory for Python and compilation. Neither computation needs a checkpoint. To repeat just one search, compile and compare as follows, changing `five` to `fano` as appropriate.

```sh
c++ -O3 -std=c++17 code/Trees/five.cpp -o five
./five > five.out
cmp certificates/Trees/five.txt five.out
```

## The seven-point plane

The file `certificates/Trees/fano.txt` starts with the numbers of tested boards and positive excesses. Each other line gives the excess, minimum rectangle count, minimum maximum load, eight decimal row masks witnessing the first minimum and eight witnessing the second. Bit zero denotes the first column and bit seven denotes the new column. The new row comes last. The original seven rows have masks 7, 25, 97, 42, 82, 76 and 52.

The binary search index has at most 21 bits. Its reflected Gray word gives exactly one deletion subset of the incidences joining the chosen border vertices. The proof shows why restoring all other missing flags reduces the problem to this search and why monotonicity of the two tables matters. The enumeration counts rectangles by which boundary they use. The Python check instead takes row intersections, enumerates four-cell rectangles and counts their loads directly. It checks every integer mask, old flag, excess and attained value. Over the 15 positive excesses there are 30 witnesses. A seven-point plane uses nonzero binary triples, with addition given by bitwise exclusive-or. All counts are integral.

## Five disjoint rectangles

The other output, `certificates/Trees/five.txt`, starts with the single assignment surviving the shared-vertex inequalities. The first two fields separated by vertical bars are rows and columns. Each entry is a decimal label mask followed by a comma and its deficit. Bit j names rectangle j. The last field gives the outgoing masks at rectangles zero through four. The next two lines give the count names and totals, which refer to auxiliary shapes or assignments, never isomorphism classes of full boards.

The C++ search partitions ten endpoint slots. The separate Python checker instead adds one abstract edge at a time. For a shape, a symmetry permutes its unconstrained unordered pairs. In each cycle a direction can be chosen in two ways if there are evenly many orientation reversals and in zero ways otherwise. Averaging the resulting products over the stabilizer counts the orbits. This checks 794 one-axis shapes, 85 paired shapes, 6,145 raw orientations and 2,182 oriented representatives. The deficit search uses the least possible common deficit for the two assignments and the endpoint degree requirements, so a single search covers every integer order from 7 through 17. Subset bounds and bit masks are exact implementations of the inequalities proved in the text. The individual tests leave 469 pairs. One pair survives the shared-vertex tests, then fails the disjoint-pair bound. The last inequality uses the larger of two lower bounds on the same quantity. Adding them would count some pairs twice.

Weights are in 0 through 11, so each product plus sum is at most 143. A 32-bit signed integer suffices for individual quantities including every sum over five labels. The lists have at most C(21,10) = 352,716 assignments each by the sum bound, even before pruning. The number of pairs over all 6,145 orientations is below 8 × 10^14, within unsigned 64-bit range. Groups have at most 64 entries, with bit positions zero through 63. Trailing-zero counts are taken only on nonzero words. A list with fewer than 64 entries can contribute only the initialized positions. The largest unordered-pair direction mask has ten bits. There are no unbounded search loops, floating-point comparisons or external inputs.

The cited order-eight exclusion is an external geometric theorem. Neither exhaustive search attempts the classification of biplanes used in that external result. The order-seventeen conclusion retains both alternatives.
