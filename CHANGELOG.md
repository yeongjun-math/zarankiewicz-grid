# Manuscript and calculation history

These entries identify working versions. No public release date, repository tag or DOI is assigned here. The proposed first tag is `v2.0.0`.

## 2.0.0 · December 2026 manuscript · review copy

### Author and license review

- The cover gives the text license. Printed page 393 records the author's research decisions, the roles of AI and the scope of formal checking. The mathematical sections and numbering are unchanged.
- The [license schedule](LICENSE.md) and three legal texts accompany the full distribution and section exports.
- The account of the author's contribution on p. 393 and in the README now describes the proposed research directions in arithmetic tensor geometry and cohomology.
- The Lean companion tracks revision `6836acf`. Its root import now exposes the main results. The [scope guide](lean/SCOPE.md) distinguishes the boundary implication from the full classification. The [replay instructions](lean/README.md#replay-from-an-extracted-copy) describe the checks included with this revision.

### Reading and checking this copy

- The cover and PDF metadata identify the review copy. The scope note distinguishes the 133-line decision procedure from a universal existence theorem. The proof of Corollary 21.1 credits Dow for the local extension step.
- The [index](docs/theorem-index.csv) adds source lines for statements and proofs, physical PDF pages and the version. Numbers and printed pages are unchanged from the underlying second manuscript.
- The integrity check now also detects unlisted files outside the documented working directories. Selected study bundles include the hidden ignore file, resolve code dependencies after following the statement graph and mark omitted documents. The [guide](REPRODUCIBILITY.md) separates standard reproduction from the longer orbit traversal. The computational programs and certificates are unchanged from the second manuscript.

### Mathematical changes from the first working manuscript

- Theorem 16.6 reaches 472 marks. The proof of Theorem 17.8 obtains the minima through 471 before the final exclusion. Corollary 17.9 treats reinsertion and Proposition 17.10 accounts for participation at the five-edge star.
- Proposition 17.13 excludes 48 rectangles by a finite reduction and six terminal arguments. The argument at eleven long edges includes the possibility of three common neighbours.
- Corollary 17.14 gives a lower bound of 19 classes. [FortyNine](docs/FortyNine.md) supplies the enumeration, witnesses, rectangle coordinates and frequency tables. Classification of all minimizers at 472 remains open.
- Section 7 separates Payne's general tests from his cyclic enumeration. Section 19 compares strict inequalities on the stated finite domain independently of the extension proof.
- The 390 earlier statement numbers are retained. The additions are 17.13 and 17.14. The 63-orbit search code and data are unchanged.

## 1.0.0 · December 2026 · earlier working manuscript

This manuscript gave the general completion threshold, two failure constructions and the numerical rectangle minima through 471 marks. At 472 it left a one-unit gap. It also treated partial planes, hypergraphs, affine data, Latin squares, signed designs and the algebraic supplement.
