# Arithmetic tensor geometry and path selection

The algebraic appendix has four finite examples with computational checks.
All other assertions have mathematical proofs. A regression test of a construction
at small parameters does not establish an asymptotic lower bound.

Run from the repository root with Python 3.10 or later. No third-party
dependencies, network, generated inputs or random seeds are needed.

~~~sh
python3 code/Alg/run.py test
python3 code/Alg/run.py verify
python3 code/Alg/run.py reproduce
~~~

The first two commands both test malformed input and verify all four finite
examples. They include the sparse construction at degree eight and the first
two word lengths. The third also checks all degrees from eight through 22
for the sparse construction and lengths through five for the two weight
constructions. A reference full run with CPython 3.15.3 on macOS arm64 took
about 8 seconds and reached about 41 MiB resident memory. The largest loop
for one family of weights visits 248,832 words. Rerunning is simpler than
saving a checkpoint. Every failure raises an exception, including in optimized
Python. Every mathematical check uses integers or exact rational numbers.

## Finite claims

| Example in the appendix | Functions | What the computation decides |
|---|---|---|
| What the central index forgets | `central`, `signatures` | Three explicit 14-by-14 arrays have the stated path matrices. Minimum cost divided by size gives 0/4, 1/3 and 2/2. |
| Degree, Smith and walk data together | `smith`, `det` | Two pairs with matching signatures have different completion outcomes. |
| A common diagonal restriction | `controls`, `middle_rank` | Two endpoint pairs support uncoupled walks in a deleted cyclic board and in a modified plane. The middle ranks are six and fourteen. |
| A nine-cell certificate | `read_board`, `check_witness`, `column_check` | An explicit 134-by-134 board has 1,129 marks, no rectangle, no admissible insertion and the twelve specified walks at the first nine pairs. |

The first three examples are constructed directly from the mathematical descriptions.
In the assignment examples, each deficit is one. Every permutation of the cost
matrix is evaluated. Costs of new cells are obtained by counting rectangles
through those cells in the enlarged board. The Smith comparisons use a signed
rational determinant of the board and two specified minors. Only nonzero pivots
are divided out. A degree obstruction after inserting the union of individually
admissible cells excludes completion, even if that union itself violates a
constraint. For the plane, points `(x,y)` are numbered `11*x+y` in the
prime field modulo 11. The remaining points are slope directions `121+s`
and vertical direction 132. The two removed slopes are 0 and 1. For the
second selected path the direction is 2 through the origin. The new row
and column both carry index 133.

`certificates/Alg/board134.txt` is the only input file to the program.
It is a mathematical witness from the research data, with one row per line
and zero-based columns. Its SHA-256 digest is
`60ff1d1223b6e2b638fa25802a52ffacbb192c9cc6ecf6f78e5aba62151fe87d`.
The verifier checks the mathematics directly. The repository manifest
checks byte identity. Before forming sets, the parser rejects the wrong
number of rows, out-of-range integers, repeated or unsorted entries and
malformed tokens. The negative tests corrupt the first row or feed the
incidence checker a rectangle. A repeated column pair detects every
rectangle. Every walk is visited by following the three edges in order.
A second check scans all pairs of columns and tests saturation by intersecting
each deficient or full row with the union of rows through the desired column.
Neither check assumes a symmetry reduction. No generation history of this
witness is needed to verify existence.

## Construction checks

* `gadget` builds the sparse board directly after the edit. Each admissible
  triple of counts is included once, in the two oriented orders where
  distinct. Full reproduction checks 1,505 triples, 199,720 selected endpoint
  pairs and 382,608 valid walks. It evaluates the representative and signed
  weights separately. The selected block can be smaller than the total
  deficient block.
* `triangular` constructs the seven possible nonempty letter sets and the
  full triangular submatrix index sets through length six. The three-letter
  orders are 3, 8, 20, 48, 112 and 256.
* `signed_parts` uses breadth-first alternating paths to place signed rectangles
  in bounded-capacity channels. `positive_parts` partitions the support using
  a balanced subdivision at each prefix. `check_words` constructs the two local
  maps separately, then visits every ordered length-m word over the twelve
  actual walks of the nine-cell witness. It checks all 9^m endpoint sums and
  also checks that representative weights are zero or one. The signed
  capacities are 2, 3, 4, 6 and 8. The representative construction uses
  2, 3, 5, 8 and 12 slots. These last values are upper bounds.

The path-weight lower bounds require the exact support specified in the
appendix and do not bound general sums of tensor restrictions. No construction
in this module settles existence of a regular board of order 12 or 17.
