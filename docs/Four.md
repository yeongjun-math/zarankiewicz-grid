# Four-direction ternary rank

The report section “Ternary relations on four directions” proves the two reductions. All instances are generated from four direction names and arithmetic modulo three. The program has no plane data or solver dependency. These computations are conditional obstructions in an affine plane of order twelve. They do not decide whether such a plane exists.

Run from the repository root.

~~~sh
python3 code/Four/run.py test
python3 code/Four/run.py verify
python3 code/Four/run.py reproduce
~~~

Python 3.10 or later and a C++17 compiler with GCC or Clang bit operations suffice. Set CXX to select the compiler, which defaults to c++. The runner compiles in a temporary directory with -std=c++17 -O3. The tested versions were CPython 3.15.3 and Apple Clang 21.0.0 on arm64. The compiled enumerator used about seven CPU seconds and 3.5 MiB maximum resident memory in a local run, excluding compilation. Wall time was about 20 seconds under concurrent load. Repeating the entire search is the restart procedure.

## What each command establishes

- The tests run a positive exact-cover instance from the product of the fields of orders three and four, using the two Latin squares given by addition and by addition after multiplying the second coordinate variable by a scalar distinct from zero and one in each factor. Deleting one row must make this particular instance infeasible. They test insertion and removal of conflicts, subtraction of packed capacities, the label arithmetic and rejection of corrupted ledgers.
- Verification checks the saved ledger and independently enumerates the 40 triangle decompositions and the 55 sorted mode lists. For each list it counts the signed assignments by matching histograms of the six positive sums and the negatives of the six complementary negative sums. It checks all later totals against the ledger. This fast check alone does not certify the exclusions.
- Reproduction regenerates both finite searches in C++, fails on any surviving instance and compares every output line with the saved ledger. The exhaustive calculation is the computational proof. The ledger records reproducible intermediate counts.

## Reading the ledger

In certificates/Four/profiles.txt the first line gives the number of triangle decompositions for one sign. The mixed line gives signed assignments, compatible decomposition choices, choices of the zero fibers, and recursive calls on the 116 points. Each profile line uses four digits, each encoding the two modes as 3r+s in sorted order. The following columns are

1. assignments satisfying the six quartet sums,
2. patterns passing the first 38 points,
3. branch positions with more than one legal choice during the assignment of the other 84 points,
4. full scalar assignments sent to the exact-cover test,
5. recursive exact-cover calls.

The double line gives the number of profiles followed by totals of those five columns. The survivor counts for the mixed and double obstructions are both zero. The counts refer to intermediate choices. No classification up to isomorphism is implied. In particular, 9,024 is the number of exact-cover instances submitted, each of which is infeasible.

## Search invariants

- The four groups have twelve physical line IDs each. IDs 0 through 23 are the signed lines in groups of six. The other 24 are zero lines. A line on the signed side is indexed by sign, its direction and its same-sign mate's direction. The first uncovered triangle edge is tried with every remaining common neighbor. Removing its three edges gives a strictly smaller instance and a unique generation order. The two signs are treated independently.
- In the mixed obstruction both sets of permutations are enumerated, and all six quartet sums must coincide. The sum determines the target. All unordered pairs of offsets are tried with repetition, subject to the necessary triangle requirements. Each triangle and each residual opposite-sign crossing uses actual zero lines. The algorithm considers every choice compatible with pairs already used, with no requirements on the remaining 22 points.
- In the double obstruction each nonzero projection must have the quartet pattern proved in the text. The integer masks store which positive direction pairs have occurred in each of three projections and, separately, which projections have already used a particular signed line in a quartet. A further array tracks how many zero lines of each label can still meet a signed line. For each signed line we retain choices supported by a simultaneous assignment of all seven crossings on that line. Any full solution supplies such an assignment. We then branch on one crossing at a time and recheck the capacities and masks. The final check uses 864 columns, one for every pair of lines from distinct directions, and includes all possible points with four zero lines. Selecting a row deletes only rows meeting an already covered column. Restoring deletion counts on backtracking preserves all other choices.
- For the double obstruction, a zero line's second label is fixed at each required point before physical names are assigned. In each direction choose the first positive line of the cyclically following direction. Every zero line meets this reference exactly once. Equal-label lines can therefore be numbered by the order of their reference intersections. This removes only permutations of indistinguishable names. No such restriction is used in the mixed run.
- Field elements are represented by 0, 1 and 2. Two coordinates are encoded by 3x+y, and all field operations reduce each coordinate separately. No floating-point operations occur. Individual capacities from zero through four occupy the low three bits of four-bit fields in a 64-bit unsigned word. A subtraction debits at most one per field. At the first exhausted field its high bit becomes one, detecting the borrow even if the unsigned word wraps. Only successful debits are committed. Masks use at most 51 bits. Each tested least-significant-bit operation has a nonzero argument. No arithmetic count affects the pruning except local capacities, conflict counts and set sizes. The latter are bounded by the finite list of rows, at most 6+32·6+84·36+6⁴. All observed event and node totals fit in the unsigned 64-bit counters.
- Recursion depths are bounded by 16 triangles, seven local assignments, 84 crossings, 116 mixed events or 144 exact-cover rows, respectively. The checked counters are generated afresh on each invocation.
