# Finding a statement and its proof

**Version 2.0.0 · review copy** · [Full report](../results/grid-research-report-v2.pdf) · [Statement index](theorem-index.csv) · [Reproduction guide](../REPRODUCIBILITY.md)

Search the CSV by `number` or LaTeX `label`. The supplied PDF has 401 pages. The cover and contents occupy the first three. Printed pp. 1–398 are PDF pages 4–401, so printed p. 28 is PDF page 31. The `pdf_page` column counts from one in the supplied PDF. If a different TeX installation changes pagination, use the statement number.

- `source`, `statement_lines` and `proof_lines` locate the result within its TeX file. The ranges are inclusive and count from one. Examples 10.1 and 12.3 contain their own arguments. The three ranges for Theorem 9.1 give the construction and the two upper-bound arguments.
- Read the start of the section and any local conventions before quoting a result. `heading_or_section` supplies the section name when the statement has no caption.
- `dependencies` lists principal direct prerequisites by number, separated by spaces. A reference to notation, a comparison or a later consequence need not be a logical dependency. A proof can use a later-numbered lemma.
- `required_modules` includes inherited computation. A blank means a mathematical argument in this report. It can still use a published theorem or have optional examples checked by code. The section table also includes these supplementary programs. The 393 entries comprise 103 theorems, 138 lemmas, 80 propositions, 63 corollaries and nine examples. Of the 393, 68 are marked `computer-assisted`.

## Paths through the proofs

### Completion and erasures

In [§1](../paper/sections/Base.tex) both axes keep their labels. For integer q ≥ 7 let k = q + 1, N = q² + q + 1, n = N + 1 and P = kN. For a rectangle-free n by n board with e ≥ P + 3, a regular completion requires both degree bounds and RS ≥ kn − e, where R and S count deficient rows and columns.

| Result | Proof and prerequisites |
|---|---|
| [5.1, p. 28 (PDF 31)](../paper/sections/Core.tex#L4-L51) | Sufficiency uses 2.2–2.3 and induction. Use 3.8 for R + S < k and 4.9 otherwise. In the exchange branch 1.2 rules out losing an old mark. |
| [5.4, p. 29 (PDF 32)](../paper/sections/Core.tex#L105-L111) | Lemma 5.3 excludes a long row or column once e ≥ P + 4. The exceptions of 5.1 then disappear. |
| [5.8, p. 31 (PDF 34)](../paper/sections/Core.tex#L263-L280) | At exactly P + 3, 5.7 reverses the split construction and 2.3 reverses the degree-bounded modification. These are families of failures. Only family (i), deletion from a regular board, completes. |
| [5.9, p. 31 (PDF 34)](../paper/sections/Core.tex#L282-L298) | Combine 5.4 and 5.8 with the converse construction of 1.3. Equality in D(q) ≥ q − 3 characterizes projective plane orders. |
| [7.2, p. 34 (PDF 37)](../paper/sections/Ext.tex#L50-L89) | The determinant and Payne's Theorems 5.1 and 5.2 give general necessary conditions. His check on 4 ≤ q ≤ 401 uses the cyclicity assumption introduced on p. 278. |
| [7.9, p. 38 (PDF 41)](../paper/sections/Ext.tex#L305-L354) | For q ≥ 7 with a projective plane and no regular antipodal plane, 7.1 and 5.8 leave families (ii) and (iii). The independent cuts in 5.7 give the full square of spread pairs. The modifications in 2.3 give the diagonal interval. Either spread is minimal exactly for balanced modifications. |
| [9.1, p. 47 (PDF 50)](../paper/sections/Dist.tex#L21-L56) | The labelled maximum counts completions on the given side length. Read 9.3 and [the linear bounds](../paper/sections/Dist.tex#L197-L217), then 9.4–9.6 and [the quadratic bounds](../paper/sections/Dist.tex#L364-L409). The regular-board existence hypothesis matters in all four ranges. |

[Core](Core.md), [Ext](Ext.md) and [Dist](Dist.md) supply checks and examples. None is required for the seven results in this table. For the long-line reconstruction, [§5.2](../paper/sections/Core.tex#L76-L103) distinguishes Davies' two rectangular bounds. The improved one is applied in 5.5 after a deletion at m = q² − 1.

### Earlier results and external inputs

- [Yan’s two completion ranges and three conjectures](../paper/front.tex#L185-L230) appear on printed p. 3 (PDF 6). Davies’s Theorem 1 gives 9.1. General nonexistence in 9.2 remains open. The [unnumbered proof of 9.3 for q ≥ 7](../paper/sections/Core.tex#L53-L62) on p. 28 (PDF 31) uses only 5.1. The interval is empty at 4. The exclusions at 5 and 6 use external computations, with z(44) < 305 sufficient at 6. Yan already treated 7, 8 and 9.
- [Yan’s Theorem 9.4](../paper/front.tex#L232-L243) needs a separate exclusion at deficit zero. The [cyclic check through order 401](../paper/sections/Ext.tex#L52-L66) cannot supply the general exclusion.
- [Remark 9.6 and the case a = 1](../paper/sections/Exceptions.tex#L329-L346) on p. 11 (PDF 14) describe one boundary example. Theorem 5.8 classifies every admissible board at P + 3. The [one-sided split](../paper/sections/Exceptions.tex#L348-L356) at P + 1 concerns an (N + 1) by N rectangle.
- [7.4](../paper/sections/Ext.tex#L131-L183) treats the determinant argument for prime powers. The [separate exclusion at q = 8](../paper/sections/Ext.tex#L240-L258) on p. 37 (PDF 40) uses Adriaensen, Bamberg and Williford. The remaining possible exceptions are primes of the form 4s² + 1.
- [Nearly regular classes](../paper/sections/Ext.tex#L361-L380) on p. 38 (PDF 41) credits the 2024–26 announcements by Bognár, Egyházi and Héger. The full 2025 TDK report was unavailable. Overlap with the ordered pairs and equality cases in 7.9 remains open.
- [27.1](../paper/sections/TransferBase.tex#L13-L50) compares complementary ranks with Kobayashi’s duality and Moorhouse’s three-direction bound. [28.1](../paper/sections/Four.tex#L18-L80) uses character sums. [28.7 and the product example](../paper/sections/Four.tex#L344-L371) distinguish four directions in a plane from a general 4-net. [34.1](../paper/sections/Sign.tex#L27-L57) gives the double cover and signing equations.

Corollary 7.9 has its own index entry. The literature comparisons and the unnumbered application of 5.1 have none. Computation flags track only the modules in the package.

### From 471 to 472 marks

Here all binary 58 by 58 boards are allowed. The quantity h counts marks between two vertices of degree at least nine. The proof order differs from the printed order.

1. [16.6, first paragraph of the proof](../paper/sections/High.tex#L460-L467) obtains 36 and 42 at 470 and 471 marks and the interval 48–49 at 472. This uses [High](High.md) and the earlier bounds.
2. [17.8–17.9](../paper/sections/Eq.tex#L519-L566) recover an order-seven plane from **every** minimizer at 471. Reinsertion into this 471-mark board creates at least seven new rectangles, forcing load at most five in a hypothetical 48-rectangle board. [Eq](Eq.md) checks placements using the graph records from High.
3. [17.10](../paper/sections/Eq.tex#L568-L694) confines h to 10–28. For h = 5, the odd participation sum 53 forces one extra rectangle through the centre, exhausting its budget of 11.
4. [17.13](../paper/sections/Eq.tex#L960-L1403) uses [FortyNine](FortyNine.md) to check the hypotheses of six final cases. For h = 11 a third common neighbour would require at least 17 participations with only 16 available. The remaining case has odd sum 37. The contradictions are proved in the text.
5. Return to [16.6](../paper/sections/High.tex#L469-L475) for the minimum 49. In [17.14](../paper/sections/Eq.tex#L1407-L1451), the [19 witnesses](../certificates/FortyNine/boards.txt) have distinct unordered pairs of intersection histograms. This proves a lower bound on classes. The 179 placements in step 4 concern 48 rectangles and count no minimizers.

### Whole lines, triples and signs

- **[20.9](../paper/sections/Plane.tex#L739-L757) and [21.1](../paper/sections/Edge.tex#L3-L23).** Fix 157 labelled points. The given 13-sets meet pairwise once. The [Plane](Plane.md) exclusions establish extension for 134–157 lines. At 133 a point of deficiency one forces a unique completion. Otherwise take any deficiency-two point. The covered pairs among its 24 uncovered neighbours form a 122-edge graph. Bipartiteness is necessary and sufficient. The two additions bring the count to 135. In the absence of deficiency one, maximum deficiency twelve gives exactly two completions, and all other cases have at most one. These statements imply no existence of a plane of order twelve.
- **[22.5](../paper/sections/Hyper.tex#L199-L237) and [22.16](../paper/sections/Hyper.tex#L875-L973).** Under [hypotheses (H)](../paper/sections/Hyper.tex#L6-L27) with 0 ≤ b < q, an embedding exists exactly when every link is (q + 1)-partite. Automatic reconstruction is proved for 2b ≤ q and for (12, 7). Edges must map to noncollinear triples. Uniqueness fixes the observed points. See [Example 22.7](../paper/sections/Hyper.tex#L270-L307) for the eleven-point obstruction.
- **[26.2](../paper/sections/Rank.tex#L409-L413) and [26.5](../paper/sections/Rank.tex#L718-L724).** With six parallel classes of order twelve on 144 labelled points and disjoint common transversals prescribed in a seventh, ternary rank at least 71 gives at most one extension. Rank 70 gives an upper bound of 56. [31.10](../paper/sections/Latin.tex#L421-L474) treats 35 specified triples. These exclusions do not cover all coordinate systems.
- **[34.5](../paper/sections/Sign.tex#L421-L433) and [34.16](../paper/sections/Sign.tex#L1078-L1195).** Keeping all points and any 66 blocks distinguishes global switching classes on fixed support. The distance bound 382 requires signability. Extension has separate hypotheses for [137 compatible columns on prescribed support](../paper/sections/Restore.tex#L485-L501) and [139 without it](../paper/sections/Restore.tex#L1112-L1132).

## Section catalogue

Page numbers below are printed pages. Each program name links to its own guide.

| Section | Page | Topic and source | Results | Checks |
|---:|---:|---|---:|---|
| 1 | 5 | [Boards, planes and missing incidences](../paper/sections/Base.tex) | 3 | [Core](Core.md) |
| 2 | 7 | [A failed vacancy test determines a plane](../paper/sections/Exceptions.tex) | 3 | [Core](Core.md) |
| 3 | 12 | [Completion from ordinary points](../paper/sections/Small.tex) | 10 | [Core](Core.md) |
| 4 | 19 | [Insertion or exchange when R + S is at least k](../paper/sections/Large.tex) | 9 | [Core](Core.md) |
| 5 | 28 | [The completion criterion and the sharp boundary](../paper/sections/Core.tex) | 9 | [Core](Core.md) |
| 6 | 32 | [Further degree tests and disjoint lines](../paper/sections/SmallAfter.tex) | 4 | [Core](Core.md) |
| 7 | 34 | [Extremal values at the next side length](../paper/sections/Ext.tex) | 9 | [Ext](Ext.md) |
| 8 | 39 | [Counting boundary boards and their first rectangles](../paper/sections/Counts.tex) | 5 | [Ext](Ext.md) |
| 9 | 47 | [Distances and the number of labelled completions](../paper/sections/Dist.tex) | 17 | [Dist](Dist.md) |
| 10 | 62 | [A check at the lower threshold](../paper/sections/Margin.tex) | 1 | [Core](Core.md) |
| 11 | 63 | [Two completion tests at two extra marks](../paper/sections/Near.tex) | 12 | [Near](Near.md) |
| 12 | 72 | [One-sided vacancy at two extra marks](../paper/sections/Vacancy.tex) | 14 | [Near](Near.md) |
| 13 | 85 | [When the full columns are forced to extend](../paper/sections/NearPlus.tex) | 11 | [Near](Near.md) |
| 14 | 97 | [Supersaturation on the board of order seven](../paper/sections/Rect.tex) | 10 | [Rect](Rect.md) |
| 15 | 109 | [Rectangles above a plane and five disjoint rectangles](../paper/sections/Trees.tex) | 9 | [Trees](Trees.md) |
| 16 | 117 | [Local rectangle counts at the upper end of the interval](../paper/sections/High.tex) | 8 | [Eq](Eq.md), [FortyNine](FortyNine.md), [High](High.md) |
| 17 | 125 | [Equality in the four-cycle bounds](../paper/sections/Eq.tex) | 14 | [Eq](Eq.md), [FortyNine](FortyNine.md), [High](High.md) |
| 18 | 146 | [Supersaturation at general orders](../paper/sections/Super.tex) | 7 | [Super](Super.md) |
| 19 | 160 | [Extending partial projective planes](../paper/sections/Partial.tex) | 16 | [Partial](Partial.md) |
| 20 | 176 | [Unique extension from 134 lines in order twelve](../paper/sections/Plane.tex) | 12 | [Plane](Plane.md) |
| 21 | 188 | [Consequences at 133 lines in order twelve](../paper/sections/Edge.tex) | 2 | [Plane](Plane.md) |
| 22 | 189 | [Reconstructing a plane from noncollinear triples](../paper/sections/Hyper.tex) | 23 | [Hyper](Hyper.md) |
| 23 | 210 | [Determining an affine plane of order twelve](../paper/sections/Affine.tex) | 14 | [Affine](Affine.md) |
| 24 | 224 | [Omitting lines in six parallel classes](../paper/sections/Omit.tex) | 12 | [Affine](Affine.md), [Omit](Omit.md) |
| 25 | 233 | [Distance and list recovery for six parallel classes](../paper/sections/Transfer.tex) | 7 | [Transfer](Transfer.md) |
| 26 | 244 | [Ternary rank and the number of affine completions](../paper/sections/Rank.tex) | 8 | [Rank](Rank.md) |
| 27 | 258 | [Complementary ranks and the short words of the affine code](../paper/sections/TransferBase.tex) | 11 | [Latin](Latin.md), [Transfer](Transfer.md) |
| 28 | 264 | [Ternary relations on four directions](../paper/sections/Four.tex) | 7 | [Four](Four.md) |
| 29 | 269 | [Consequences of complementary ranks](../paper/sections/TransferPlus.tex) | 5 | [Four](Four.md), [Rank](Rank.md), [Transfer](Transfer.md) |
| 30 | 274 | [Triangle coordinates and packings in Latin squares](../paper/sections/Early.tex) | 6 | [Early](Early.md) |
| 31 | 285 | [Three prescribed directions in order twelve](../paper/sections/Latin.tex) | 14 | [Latin](Latin.md), [Plane](Plane.md) |
| 32 | 294 | [Weight gaps for binary transversal covers](../paper/sections/Parity.tex) | 4 | [Latin](Latin.md), [Parity](Parity.md) |
| 33 | 299 | [Restrictions on the two triangle squares](../paper/sections/Cyclic.tex) | 7 | [Cyclic](Cyclic.md) |
| 34 | 306 | [Signed biplanes of order-17 antipodal planes](../paper/sections/Sign.tex) | 24 | [Sign](Sign.md) |
| 35 | 331 | [Necessary conditions at 89 nonconstant blocks](../paper/sections/Balance.tex) | 2 | [Balance](Balance.md) |
| 36 | 336 | [Binary obstructions from pairs of points](../paper/sections/Faces.tex) | 6 | [Sign](Sign.md) |
| 37 | 341 | [Signing symmetries, cycle parity and small supports](../paper/sections/GenSign.tex) | 3 | [Sign](Sign.md) |
| 38 | 346 | [Odd order actions on signable biplanes](../paper/sections/Odd.tex) | 7 | [Odd](Odd.md) |
| 39 | 354 | [Completing partial signings at order seventeen](../paper/sections/Restore.tex) | 20 | [Restore](Restore.md) |
| 40 | 375 | [Incidence matrices, six-cycles and a restricted model](../paper/sections/EarlyExtra.tex) | 6 | [EarlyExtra](EarlyExtra.md) |
| 41 | 379 | [Arithmetic tensor geometry and path selection](../paper/sections/Alg.tex) | 22 | [Alg](Alg.md) |
