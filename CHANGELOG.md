# Manuscript and calculation history

These entries identify working versions. No public release date, repository tag or DOI is assigned here.

## 2.0.0 · December 2026 manuscript · review copy

### Literature and proof revisions

- The [introduction](paper/front.tex#L174-L243) separates Yan’s two completion ranges, Davies’s rectangular bound and the open existence question. The [unnumbered proof after 5.1](paper/sections/Core.tex#L53-L62) yields Conjecture 9.3 for every integer q ≥ 7. The interval is empty at 4. Orders 5 and 6 use external computations by Yan. At 6 the bound z(44) < 305 suffices. Yan’s earlier work already handles 7, 8 and 9. At deficit zero the argument for Yan’s Theorem 9.4 needs a separate exclusion of regular boards.
- Section 2 identifies Yan’s triangle construction with the case a = 1 of 2.3. Sections 2 and 5 compare both square constructions with the rectangular equality cases of Damásdi, Héger and Szőnyi. Section 7 distinguishes projective and regular antipodal planes, Payne’s cyclic check, the prime exceptions in 7.4 and the external calculation for order eight.
- [Corollary 7.9](paper/sections/Ext.tex#L305-L354) derives all ordered degree spreads and the balanced equality cases from 2.3, 5.7, 5.8 and 7.1 under plane existence and regular antipodal plane nonexistence. It preserves the earlier numbering. [Earlier announcements](paper/sections/Ext.tex#L361-L380) by Bognár, Egyházi and Héger in 2024–26 concern nearly regular classes. The full joint TDK report was unavailable, so overlap with its results remains open.
- Sections 27–28 distinguish ranks inside an affine plane from ranks of general nets and cite Moorhouse and Kobayashi. Section 34 credits Biggs and Ito for the double cover and the sign condition on 4-cycles.
- [Section 31](paper/sections/Latin.tex) compares 27.11, 31.6, 31.10 and 31.12 with Kobayashi’s exploratory notes at revision `1131a6d`. The comparison adds no proof dependency. SageMath credits the five squares to Brendan McKay.

### Authorship and verification

- The [contribution statement](paper/back.tex#L134-L161) and the README describe the author’s research design, AI contributions and verification limits. For integers q ≥ 7 the Lean proofs include the full classification in Theorem 5.8 and Yan’s Conjecture 9.3. The ordered degree spreads, minimum and equality cases in Corollary 7.9 remain unformalized.
- The [license schedule](LICENSE.md) and three legal texts accompany the full distribution and section exports.
- The [Lean companion](lean/README.md) includes the proof sources from private development commit `2c283e4`. The [scope guide](lean/SCOPE.md) distinguishes unique types from construction witnesses and traces the dependencies on Davies’s Theorems 1–3. The [replay instructions](lean/README.md#replay-from-an-extracted-copy) cover 157 kernel modules, 92 examples and 41 dependency checks.

### Reading and checking this copy

- The cover and PDF metadata identify the review copy. The scope note distinguishes the 133-line decision procedure from a universal existence theorem. The proof of Corollary 21.1 credits Dow for the local extension step.
- The [index](docs/theorem-index.csv) records statement and proof lines, physical PDF pages and the version. It lists 393 statements, including 68 with direct or inherited computational dependencies. Corollary 7.9 starts on printed p. 38 (PDF 41). The 346 existing entries in §§8–41 each move forward one page. Corollary 28.2 starts on p. 265 (PDF 268). The PDF has 401 pages, with printed pp. 1–398 following the cover and contents.
- The integrity check now also detects unlisted files outside the documented working directories. Selected study bundles include the hidden ignore file, resolve code dependencies after following the statement graph and mark omitted documents. The [guide](REPRODUCIBILITY.md) separates standard reproduction from the longer orbit traversal. The computational programs and certificates are unchanged from the second manuscript.

### Mathematical changes from the first working manuscript

- Theorem 16.6 reaches 472 marks. The proof of Theorem 17.8 obtains the minima through 471 before the final exclusion. Corollary 17.9 treats reinsertion and Proposition 17.10 accounts for participation at the five-edge star.
- Proposition 17.13 excludes 48 rectangles by a finite reduction and six terminal arguments. The argument at eleven long edges includes the possibility of three common neighbours.
- Corollary 17.14 gives a lower bound of 19 classes. [FortyNine](docs/FortyNine.md) supplies the enumeration, witnesses, rectangle coordinates and frequency tables. Classification of all minimizers at 472 remains open.
- Section 7 separates Payne's general tests from his cyclic enumeration. Section 19 compares strict inequalities on the stated finite domain independently of the extension proof.
- The original 390 statement numbers are retained. The additions are 7.9, 17.13 and 17.14. The 63-orbit search code and data are unchanged.

## 1.0.0 · December 2026 · earlier working manuscript

This manuscript gave the general completion threshold, two failure constructions and the numerical rectangle minima through 471 marks. At 472 it left a one-unit gap. It also treated partial planes, hypergraphs, affine data, Latin squares, signed designs and the algebraic supplement.
