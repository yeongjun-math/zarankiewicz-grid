# Unique extension from 134 lines

The source section [Unique extension from 134 lines in order twelve](../paper/sections/Plane.tex) uses the residual Gram representation, deficiency-three lemma, bipartite representation, fractional uniqueness and local graph criterion from [Extending partial projective planes](../paper/sections/Partial.tex). Only the numerical exclusions require computation. The implementation uses the Python standard library and accepts no external research database.

Run from the repository root with Python 3.10 or newer. The reported run used CPython 3.15.3 on arm64 macOS.

```sh
python3 code/Plane/run.py test
python3 code/Plane/run.py verify
python3 code/Plane/run.py reproduce
```

* `test` compares the maximal clique enumerator with subset search on all 1,024 labelled simple graphs of order five. It checks exact roots and a support capacity with four selected positions. It reconstructs the plane of order three from each of 2,380 labelled deletions of zero to five lines and an order-four plane after deleting six lines with no three concurrent. The latter example exercises a stage without any deficiency-one point. Its four-element field uses bit polynomials modulo the irreducible polynomial (u^2+u+1) over the binary field. The input reader rejects a redundant element, an internal duplicate, a duplicate line, a Boolean label, an out-of-range label and a short line.
* `verify` regenerates the entire finite argument and compares the results with [the reference transcript](../certificates/Plane/profiles.json). The transcript records stage counts, digests of sorted records and final numerical constraints. The program always recomputes the exclusions from scratch before accepting the transcript.
* `reproduce` runs both. One full run took about 9 seconds with peak resident memory of 26 MiB, including interpreter overhead. Timings vary. No checkpoint or network access is required.

## How to audit the computation

1. For each missing-line count from 14 to 23, `bounds` enumerates the deficiency multiplicities, `patterns` builds sorted lists of bipartition sizes and `records` considers all edge counts in the proved intervals. Equal part sizes are ordered by edge counts. An emitted tuple consists of part sizes, edge counts and the decreasing list of deficiencies at least three. The four missing-line counts from 14 through 17 have empty outputs. The ten lists total 6,248 distinct records. For a digest, serialize the sorted list of tuples as compact JSON arrays without spaces or a line terminator, encode as UTF-8 and take SHA-256.
2. `connected` verifies the additional premises for the hand arguments in every connected profile. `star_data` and `special` apply the integral support and rational square tests in the remaining cases. They leave two-component profiles with total vertex count 22 or 23.
3. `survivors` recalculates the moment bounds and rules out the absence of a required anchor. `solutions` constructs every rational residual vector in a two- or three-dimensional weighted inner product by orthogonal projection and both signs along the perpendicular line. Nonnegative rational square roots are accepted only after an integer square root and exact comparison. The proof explains why no irrational coordinates are needed.
4. `groups` builds a graph on the resulting types. It exhausts maximal cliques by taking one pivot and branching outside its open neighbourhood. Capacity bounds, the two common orientations and both component moments are tested. The 562 attempts leave six maximal cliques in three profiles. Capacity also forces a type allowing the coordinate denominator bound five. The check confirms the possible scaled part sums in both orientations.
5. `final_test` uses the two quadratics on these part sums. It exhausts signed weak partitions, all allowed integer offsets and all attainable sums and squared norms for the remaining entries. Swapping equal-deficiency rows and merging equal sums preserve the attainable totals. The resulting sets have 526, 3,450 and 11,968 members. In order, 0, 4 and 149 meet the first target. None meets both targets. A joint hit terminates verification with an exception.

All loop bounds are finite. Recursive calls in the multiplicity search reduce the largest possible deficiency. Clique recursion strictly increases clique size. Python integers have arbitrary precision and the projection calculations use exact fractions. No geometric decision uses floating point. Failure checks remain active under optimized Python.

## Scope and input

For a given order-12 input, `extend(12, rows)` in [the implementation](../code/Plane/run.py) takes a sequence of 134 to 157 raw sequences of 13 distinct integer labels in the range 0 through 156. Every pair of rows must share precisely one label. The function validates before collapsing the rows to sets and returns the full set of lines as frozen sets. Every loop adds a checked line. Its other orders are used only for small examples.

No order-12 plane is supplied or presumed to exist. The numerical proof excludes a partial plane with at least 134 lines and fewer than 157 that cannot accept a next line. It does not assert automatic extension from 133 lines, and it does not treat arbitrary disjoint lines on 158 points.
