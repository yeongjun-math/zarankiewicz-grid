# Arithmetic checks for partial projective planes

The section *Extending partial projective planes* proves its general extension bound and its separate order-twelve bound through 136 lines without computational assistance. These supplementary tests check constants, finite parameter ranges and examples of invalid parameters. The additional arguments for the 134-line theorem have a separate program in [Plane](Plane.md).

From the repository root, use Python 3.10 or newer with only the standard library.

```sh
python3 code/Partial/run.py test
python3 code/Partial/run.py verify
python3 code/Partial/run.py reproduce
```

* The first command checks four threshold values, a compatible parity sample, an incompatible one and five invalid inputs. It rejects invalid orders, out-of-range entries, incorrect totals and too many deficient directions.
* The second checks the three exceptional diagrams by the arm determinant formula, the admissible part sizes and arithmetic for the 136-line proof, and the direction profiles needed for the 96-transversal bound. Positive directional deficiencies are between two and eleven and sum to 24, so three to ten positive entries suffice. Sorting identifies permutations only. All nondecreasing tuples in this range are tested for the sum and parity restrictions. The five survivors are integer profiles, with no claim that an incidence structure realizes them.
* Full reproduction also checks the three ranges of the general bound through order 1000. The loops start at the smallest deficit possible after deficiency-one lines have been removed. The first range runs through the integer part of `(4q+3)/3`. For orders at least 20 the second and third continue to the integer parts of `(16q+24)/11` and `50q/33`, adding only previously uncovered values. The third range tests every underlying coordinate count strictly above `177t/200` through `t+1`. Only the trace check applies at the last count. The program uses the proved integer lower bound on the minimum deficiency for the denominator test on the remaining counts.

The full test checks 166,482, 61,684 and 28,162 order-deficit pairs in the respective ranges, including 3,311,830 triples in the last range. Arithmetic uses arbitrary-precision integers and exact rational numbers. All loops have explicit finite ranges. Test failures return nonzero even under optimized Python. No external files or random inputs are read. On an arm64 system with CPython 3.15.3 the full run took about five seconds with peak resident memory below 17 MB. The two shorter checks took under a second each. These timings are illustrative.

## Finite comparison of the displayed benchmarks

Verification and reproduction compare the general sufficient condition against the formulas specified at the start of Section 19 for every integer order from 12 through 6000. For Y = (1 + √5)q/2 − 17√(q/5), the sign test first checks the sign of 5q − 10z + 5q√5 before comparing its square with 5780q. Integer bisection gives the largest z strictly below Y. Independent dyadic enclosures of both radicals check that endpoint. The final comparator adds one only for q ≥ 3900. The strict gains are exactly 12 through 5428 and 5430, 5432, 5434 on this interval. The analytic tail and the distinct 134-line result are in the report. This comparison is independent of the proof of the general extension theorem.
