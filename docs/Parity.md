# Binary transversal-cover weights

The report section *Weight gaps for binary transversal covers* proves the two-column gap by hand. The four-column gap uses the scripts here. From the repository root run

~~~sh
python3 code/Parity/run.py test
python3 code/Parity/run.py verify
python3 code/Parity/run.py reproduce
~~~

Python 3.10 or later and a C++17 compiler suffice. The two full commands both compile with CXX (default c++) and flags -std=c++17 -O3 in a temporary directory. Python 3.15.3 and Apple Clang 21.0.0 took under six seconds per full command on a shared arm64 machine. Allow 128 MiB for compilation. The small test checks an inverse, damaged records and one rational type count. Both full modes recompute all nineteen cases by integer search and verify the initial Gram counts by direct rational elimination.

Each row of [the count file](../certificates/Parity/counts.txt) gives b, m, initial number of triples (x,y,p), passes through the deletion rules, final number of four-tuples (x,y,p,j), last-pass seven-triple lists satisfying the sum bounds, those also passing the inner-product bounds, and largest surviving p. A zero in column seven is a contradiction since there must be a point in the first transversal outside the second. Otherwise column eight must be below two to certify the contradiction with the total overlap. The algorithm exits with an error on stagnation.

The C++ implementation uses signed 64-bit or wider integers for the forms. Here N is at most 41, Q at most 24 and D at most 107, where D is N times the Schur complement called Delta in the paper. The multiplier 2NQD is below 211,000. Absolute values of s, d and Na from the proof are at most 22, 5 and 378. These bounds give a scaled bilinear form of absolute value below 9 million. The tested integers range from zero to eleven, so squares and norm products stay below 200 trillion. The counter for ordered nondecreasing lists is bounded by 288 to the seventh power, below the signed 64-bit limit. Array sizes cover 36 times 8 triples, six values of j and sums through (5,5,7) in the dynamic program. Every nonterminal pass removes a type. No floating-point rounding or unchecked heuristic is used.

For a second full calculation with Python alone, run
~~~sh
python3 code/Parity/independent.py
~~~
This optional check solves both Gram systems over the rationals for each local type. It generates sorted lists by memoized target sums, retains all feasible four-component totals at points of type 00, and compares every output field in the nineteen records. It can run independently of the C++ implementation.
