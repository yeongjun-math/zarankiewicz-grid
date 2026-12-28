# Checking the regular completion threshold

The argument for the degree criterion and Theorems A and B is entirely mathematical. These tests exercise the boundary constructions and show why the product of the two deficient counts ceases to decide the question one mark earlier. They make no assumption about a classification of finite planes.

The [deduction of Yan’s Conjecture 9.3 for q ≥ 7](../paper/sections/Core.tex#L53-L62) uses only Theorem 5.1 and the caps. The [small-order discussion](../paper/front.tex#L218-L230) treats q = 4 by the empty interval and cites external computations for 5 and 6. At 6 an upper bound strictly below 305 suffices. Yan’s three-order paper already treats the positive deficits at 7, 8 and 9. The [zero-deficit step in 9.4](../paper/front.tex#L232-L243) requires a separate exclusion of regular boards. This module does not reproduce those external results.

Use CPython 3.10 or later with the standard library from the root of the distribution.

~~~sh
python3 code/Core/run.py test
python3 code/Core/run.py verify
python3 code/Core/run.py reproduce
~~~

* The small test constructs the incidence board of order two, checks both degree lists and all blanks, and rejects malformed, repeated, rectangular or out-of-range examples. A proposed use of the criterion below its threshold must fail.
* Verification uses homogeneous coordinates at order seven. In the bounded modification with parameter three, each of 439 deletions with two full endpoints has exactly one addable cell. Restoring it leaves a saturated board of positive deficit. The two degree bounds and the product inequality therefore fail as a sufficient test at 458 marks.
* Reproduction also constructs all 44 parameter choices in the selected prime orders 7, 11, 13 and 17. It exercises 4,096 ordered splits at a fixed index and 602 ordered splits at two fixed distinct indices in order seven. The latter use the three options on each matching edge and exclude assignments missing either selected side. These counts have fixed labels.

Each entry is checked before setting its bit. Repetition of a pair of columns in distinct rows is exactly a rectangle. For a row, the rows that meet it eliminate the points already connected to it by paths of length three, as well as the row's own points. The prime-field construction uses integer residues and unique representatives of projective points. Python integers suffice throughout and the Cartesian products have fixed finite lengths. No random sampling or external data are used. See also [the labelled enumeration](Ext.md).
