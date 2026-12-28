# Extremal values and labelled boundary counts

The numbered results in [the extremal section](../paper/sections/Ext.tex) and
[the counting section](../paper/sections/Counts.tex) need no local computation.
The computations here check two numerical tables and the split construction
on a fixed example. [Theorem 7.4](../paper/sections/Ext.tex#L131-L183) leaves the order-eight
extremal formula to an [external signing test](../paper/sections/Ext.tex#L240-L258).
The possible prime exceptions concern q itself, so higher powers of these
primes are covered. This program does not repeat the cited computer-assisted
exclusions for orders eight and ten.

## Ordered degree spreads

[Corollary 7.9](../paper/sections/Ext.tex#L305-L354) uses [7.1](../paper/sections/Ext.tex#L17-L48) and [5.8](../paper/sections/Core.tex#L263-L280). For an integer $q\ge7$, assume a projective plane of order $q$ exists and a regular antipodal plane of that order does not. Write $L_q=\lceil(q-2)/2\rceil$ and $H_q=1+\lfloor q/2\rfloor$. Each spread is the maximum degree minus the minimum within one axis.

| Family at $P+3$ | Ordered pairs, rows first | Why the range is exact |
|---|---|---|
| (ii), [split construction](../paper/sections/Core.tex#L200-L261) | All pairs from $\lbrace H_q,\ldots,q\rbrace^{2}$ | Row degrees use the column pieces, column degrees the row pieces. A zero-size cut gives spread $q$. At a common index the empty diagonal block permits both cuts independently. Distinct indices add no pairs. |
| (iii), [bounded modification](../paper/sections/Exceptions.tex#L237-L327) | $(d,d)$ for $L_q\le d\le q-2$ | The two extra degrees on each side are $a+2$ and $q-a+2$. Transposition preserves the family. Either spread is minimal exactly when the two parts differ by at most one. |

The two sets overlap. There are 17, 18 and 26 distinct pairs at orders 7, 8 and 9. These are counts of degree pairs. The labelled arrangements checked below have different multiplicities. The proof of 7.9 requires no program. Its [literature note](../paper/sections/Ext.tex#L361-L380) distinguishes the earlier announcements about nearly regular classes from the scope of the available abstracts.

## Commands and scope

Run from the repository root with Python 3.10 or later. The checker uses
only the standard library. The measurements below are from a single run on
macOS with Python 3.15.3. They include process startup and are approximate.

```sh
python3 code/Ext/run.py test
python3 code/Ext/run.py verify
python3 code/Ext/run.py reproduce
```

| Mode | Checks | Wall time | Peak resident memory |
| --- | --- | ---: | ---: |
| test | Small literal boards and four rejection cases | 0.29 s | 16.4 MiB |
| verify | Closed formulas and 21 table entries | 0.32 s | 18.4 MiB |
| reproduce | Verification plus direct enumeration on the order-seven core | 3.64 s | 47.0 MiB |

Failed checks cause a nonzero exit. Each invocation starts from scratch.
The only input file is [counts.json](../certificates/Ext/counts.json).
Its six fields are integers. Duplicate keys, incorrect values, missing
keys and extra keys fail verification. The program uses arbitrary-precision
integers, including for the Gram determinant and its integer square root.

## Arithmetic tables

The checker independently evaluates the side length, the determinant
obstruction and the asserted numerical value or upper bound for each
triple `(q,n,value)` in the two tables. For the 15 exact entries it
divides out the smallest prime divisor of the order until it certifies
a prime power. For the six upper bounds it tests the residue of the
order modulo four and tries every possible first nonnegative summand
in a representation as a sum of two squares. The program evaluates
the data in its own table. It does not parse the typeset source.

## Core and split arrangements

For the prime orders used here, remove the line at infinity and the
origin, with their incident objects, from the projective plane. The
remaining points and lines can both be represented by nonzero vectors
of length two over the prime field. A line with vector `a` contains
the point `x` exactly when their dot product equals one modulo the
prime. The incidence matrix is symmetric in this indexing. A row class
consists of the nonzero multiples of a vector. Its paired point class
consists of the nonzero orthogonal vectors. The representatives are
`(1,t)` for all residues `t`, followed by `(0,1)`. Bit sets represent
both pieces of each pair.

The split construction theorem gives three possibilities.

1. Include the pair with both pieces empty exactly once.
2. For one direction, split the rows and points of that direction
   between two pairs. Keep the least-indexed row in the first pair to
   select one of the two possible orders. Discard a wholly empty second
   pair, already covered in step 1.
3. For distinct directions, choose a nonempty row subset in the first
   class, then a nonempty point subset in the second class outside the
   selected rows. This is the unique mixed pair. The two residual pairs
   are forced. Directions are ordered by their row and point roles.

The subset loop visits all submasks in decreasing order through zero.
The complete lists of arrangements are used without any isomorphism
test. No other plane or labelling is enumerated.

## Insertion weights

For a piece with row set B and point set A, a candidate core point c
must lie outside A, on no row of B, and on no core row meeting A.
These are precisely the conditions for the new mark on the associated
line to have just one three-path. The candidate rows follow by duality.
The checker forms unions of neighborhoods to test these conditions.
For the two-mark weight it multiplies the two candidate totals and
subtracts the number of incidences between candidate rows and points
at the same pair. Each such incidence would create a third rectangle.

At order three, the program constructs the full binary board for each
of the 53 arrangements and counts three-paths at every blank by row
intersections. It tries every unordered pair of blanks of individual
cost one, recomputing the number of rectangles after both insertions.
It compares both weights with the set-based calculation for each
arrangement. This is a small test of the formulas, with no extension of
the classification theorem to that order. Negative tests reject a
duplicate field, a composite modulus, incompatible pieces and a
corrupted total.

At order seven, the direct enumeration must give the following totals.

| Quantity for the fixed core | Value |
| --- | ---: |
| Empty pair or one direction | 16,377 |
| Two distinct directions | 33,712 |
| All arrangements | 50,089 |
| Single insertions | 480,192 |
| Pairs of insertions giving exactly two rectangles | 1,134,144 |

The last three rows give the coefficient H and the coefficients of Z
in 4T₁ and 16T₂, respectively. The labelled counts also require the
plane factor Z and the deletion multiplicities in the paper.
The enumeration does not count bounded modifications or regular boards,
and it cannot establish the general classification or its sharp range.
