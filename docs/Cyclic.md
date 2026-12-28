# The two triangle squares

This module supports the cyclic exclusion, the permutation group corollary and the joint distance theorem in the report. The order of the plane is 12. Both squares have order 11. Every distance uses the same labelling of the two squares.

## Running the checks

From the repository root use Python 3.10 or later and either Clang or GCC with C++17, unsigned 128-bit integers and the built-in bit operations for population count and trailing zeros. The flag set is `-O3 -std=c++17`. Python uses its standard library. The build uses a temporary directory and takes the compiler name from CXX, defaulting to c++.

~~~sh
python3 code/Cyclic/run.py test
python3 code/Cyclic/run.py verify
python3 code/Cyclic/run.py reproduce
python3 code/Cyclic/run.py full --jobs 2
~~~

* **test** checks the numbers of maps at orders 3, 5 and 7, accepts the certificate format and rejects truncated, overlong and nonpositive-multiplier inputs.
* **verify** independently constructs 3,441 maps by assigning images in increasing input order. Three generators produce the 63 orbits. The command checks the recorded count table and all six length-six survivors by Python sets. It also exhausts the two permutation group checks. It cannot certify that no earlier family was overlooked.
* **reproduce** additionally exhausts the distance calculation from the integer inequalities. It compiles the independent star enumerator and checks that its orbit table matches the Python computation.
* **full** additionally exhausts the star search on the requested orbits, by default all 63. Only this search regenerates early elimination counts. It checks the entire row and the individual terminal families per orbit. A complete fresh run on all 63 orbits gives an independent check of exhaustiveness.

Full runs write one checkpoint per successful orbit under build/cyclic, keyed by the source digest. Repeating the command uses matching checkpoints. Each line states whether it was recomputed or reused. Use a trusted checkpoint directory. To disregard all cached outputs, add --fresh. A single-orbit test and a resumed range could use

~~~sh
python3 code/Cyclic/run.py full --first 6 --last 6 --fresh
python3 code/Cyclic/run.py full --first 1 --last 12 --jobs 2
python3 code/Cyclic/run.py full --jobs 2
~~~

The first and second examples cover only the displayed ranges. The full default is independent of their order. Use --cache to move the checkpoint directory.

## Evidence and resources

Two previous full enumerations, using different programs for the same finite reduction, agreed at every prefix for each of the 63 orbits. The first working manuscript compared both sets of records. An initial pass recomputed seven orbits. The implementation for that manuscript then completed a fresh, independent enumeration on all 63 orbits using five workers. Each per-orbit row and all six terminal families agreed. A subsequent two-worker run reused all 63 locally generated checkpoints and verified their contents. The distance and permutation group calculations also ran in full. The fresh search took about 29 minutes under the observed shared load, with about 65 minutes of user CPU time. The second working manuscript retains these inputs and programs byte for byte. Its comparison of saved receipts is a restart check. These are historical runs. Standard reproduction omits this traversal. The repository contains no checkpoint cache.

Under load on arm64 with Python 3.15.3 and Apple Clang, verification took about 1.3 seconds and 28 MiB, and the standard reproduction about 8 seconds with a largest child process of about 117 MiB including compilation. A full-search worker stores about 14 MiB of tables plus runtime overhead. Reserve 256 MiB for compilation and 64 MiB per worker. A tested orbit took roughly 60 CPU seconds and 2 to 3 minutes of wall time under contention. Allow 1 to 3 hours for a serial fresh search. This estimate depends on scheduling and hardware.

## Certificate formats and safeguards

* `counts.txt` has one row per lexicographic orbit representative. Its columns give the map H, orbit size, initial family count, then counts after simultaneously requiring 1 through 7 additional lines. The total 104,452,666 counts representative families. The orbit-weighted initial count is 5,700,790,200.
* `stars.txt` contains H and the ten functions of each survivor after six lines. Each map lists its images at 0 through 10 and uses a for ten. The Python test regenerates every available seventh line and verifies the nonexistence of a disjoint choice. Explicit intersections give the required counts 0 or 1.
* `rules.txt` consists of 31 rows of 77 integers from the original distance certificates. Each row holds d, e, ten linear coefficients, 55 pair coefficients in upper triangular row order and ten further linear coefficients. Only their verified inequalities enter the proof. The method by which these integers were found is immaterial to the test.
* `distance.txt` records the two local counts, the three stages of profile filtering and the seven residual profiles. The last column counts Latin leaves in the chosen normalization.

The C++ star search fills the ten nonzero differences one by one and rejects repeated coordinates. Padding bits in the domain masks are zero. Each of ten initial lists contains 379 or 389 functions. Maps and all transformed images are checked against the complete set. Ten independent choices give an upper bound of 389 to the tenth power, below 2 to the 87th power. The counters are unsigned 128-bit and the output range is checked before conversion. Cell indices are 0 through 120. Nonempty word checks precede trailing-zero instructions. Pair masks enforce exact intersections, and each independent line search decreases the number of unassigned lines until it reaches zero.

The distance checker uses signed 64-bit scores. Coefficient magnitudes are bounded by 100,000,000. Twice a global score is bounded in magnitude by twice that bound times the sum of 16 times 24 and 276, from single points and unordered pairs. The local scores and right sides are smaller than the same conservative bound. All counts of ten-vectors have at most binom(34,10) = 131,128,140 possibilities. The Latin recursion tests for excess leaves before incrementing. At every step a positive multiplicity decreases. Independent row and column symbol checks close each leaf.

The group calculation uses exact Python integers, checks group orders and transitivity, and enumerates one derangement at a time up to simultaneous conjugation and inversion. The order classification comes from Butler and McKay, Table 11A. The procedure in groups.py verifies the two representative groups using their own generators.

No step requires a floating-point tolerance or a solver. These restrictions alone do not settle existence of a plane of order twelve.
