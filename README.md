# Completion, Stability, and Supersaturation in the Zarankiewicz Problem and Finite Projective Planes

**Yeongjun Kim** · Department of Mathematics Education, Seoul National University · [ORCID 0000-0001-8809-2154](https://orcid.org/0000-0001-8809-2154)

Research report and computational materials · December 2026 manuscript · **Version 2.0.0 for review**

[Read the PDF](results/grid-research-report-v2.pdf) · [Find a proof](docs/index.md) · [Search the statement index](docs/theorem-index.csv) · [Reproduce the calculations](REPRODUCIBILITY.md)

When does a rectangle-free board near the extremal size determine its own regular completion? Here a rectangle consists of four marks in the corners of two rows and two columns. A regular completion keeps every mark and every label, creates no rectangle and gives every row and column the same prescribed degree.

## A degree test for completion

Fix an integer $q\ge 7$ and put $k=q+1$, $N=q^2+q+1$, $n=N+1$ and $P=kN$. Start with a rectangle-free $n\times n$ board with $e\ge P+3$ marks. Let $R$ and $S$ count rows and columns of degree below $k$. By [Theorem 5.1](paper/sections/Core.tex#L4-L51), a regular completion exists exactly when

- every row and column has degree at most $k$, and
- $RS\ge kn-e$.

When both tests pass, fill every blank that could individually be marked without creating a rectangle. These insertions work together and give the unique completion.

| What changes at the boundary? | Where to read |
|---|---|
| At $P+4$ marks or more every such input completes. | [Theorem 5.4](paper/sections/Core.tex#L97-L103), p. 29 |
| At $P+3$ there are three families. Only deletions from a regular board complete. Either failure construction recovers a projective plane of order $q$. | [Theorem 5.8](paper/sections/Core.tex#L252-L269), p. 31 |
| The largest deficit for which every input completes is at least $q-3$. Equality holds exactly when an order-$q$ plane exists. | [Theorem 5.9](paper/sections/Core.tex#L271-L287), p. 31 |
| At $P+2$ the degree and product tests can both pass on a board that has no completion. | [Example 10.1](paper/sections/Margin.tex#L3-L15), p. 61 |

## Other questions and limits

- **Extremal size.** [§7](paper/sections/Ext.tex) gives $z(58)=459$ and equates $z(158)=2044$ with existence of a plane of order twelve. [Yan’s preprint, Theorem 1.2](https://doi.org/10.5281/zenodo.23292090) gives the values for sides 58, 74 and 92. Payne's general arithmetic conditions precede the cyclicity assumption. The reported exclusion through order 401 concerns cyclic examples.
- **Labelled completions.** [Theorem 9.1](paper/sections/Dist.tex#L21-L56) gives the maximum $\lfloor h/(k-1)\rfloor!$ after $h$ erasures in four specified ranges, provided a regular board of the given size exists. Otherwise the maximum is zero.
- **Rectangles on a 58 by 58 board.** For arbitrary boards with 459 through 472 marks, [Theorem 16.6](paper/sections/High.tex#L452-L475) gives $\lfloor(e-458)^2/4\rfloor$. [Theorem 17.8](paper/sections/Eq.tex#L519-L552) describes every minimizer at 470 and 471. At 472 the minimum is **49**. [Corollary 17.14](paper/sections/Eq.tex#L1407-L1451) exhibits **at least 19** classes even allowing independent row and column permutations and transposition. A complete classification remains open.
- **Lines of order twelve.** Fix 157 points and distinct 13-sets meeting pairwise once. [Theorem 20.9](paper/sections/Plane.tex#L739-L757) gives unique extension for 134 through 157 lines. At 133 lines [Corollary 21.1](paper/sections/Edge.tex#L3-L23) gives a local test and at most two completions. A deficiency-one point forces a unique completion. The report does not prove that all 133-line inputs extend.
- **Triples and signed designs.** [§22](paper/sections/Hyper.tex) separates recognition by link partitions from automatic reconstruction. [§34](paper/sections/Sign.tex) and [§39](paper/sections/Restore.tex) distinguish detecting global classes on a fixed support from extending a partial signing. Neither the order-twelve plane question nor existence of a regular antipodal plane of order seventeen is settled here.

The [reading guide](docs/index.md) covers all seven parts, including recovery from affine and Latin square data and the independent algebraic supplement. The report contains 399 PDF pages, 41 sections and 392 numbered statements, including lemmas and examples. Of these, 68 depend directly or indirectly on computation. These counts carry no claim of priority.

## Partial Lean formalization

The [Lean companion](lean/README.md) contains the sources checked at internal Lean development commit `6836acf176c42727914ce6bbce689da2bfb6ec5b`. Use `import Grid` for the full API or `import Grid.Main.Criterion` for the degree criterion alone. A separate AI-assisted audit compared these statements with the corresponding claims in Section 5. The packaged proofs were rebuilt and checked after extraction.

For $q\ge7$, the proofs cover the degree criterion and unique completion formula of Theorem 5.1, Theorem 5.4, and the threshold bound and equality characterization of Theorem 5.9. At $P+3$ a failure implies the existence of a plane. This implication does not give the full three-family classification in Theorem 5.8. The [scope guide](lean/SCOPE.md) gives exact targets and dependencies. The degree criterion is independent of Davies's results. The proof above the boundary uses `oneSidedUpper`. The boundary implication and equality criterion also use `affineEquality`. The Lean proofs do not cover the full report, the computational certificates or the separate degree-spread classification.

Run `make integrity` on a clean checkout before building. Copy the `lean/` directory to a separate location for the [Lean checks](lean/README.md#replay-from-an-extracted-copy). Local Lake files are outside the distributed inventory.

## Check a result

Use a clean copy with Python 3.10 or newer, assertions enabled, GNU Make and a C++17 compiler supporting unsigned 128-bit integers. The PDF build needs pdfLaTeX and BibTeX. The supplied PDF can be read without TeX.

~~~sh
make integrity
make paper
make test
make verify
make reproduce
~~~

The [reproduction guide](REPRODUCIBILITY.md) explains how to select modules, resume work and interpret a passing check. Standard reproduction covers 28 modules. The exhaustive 63-orbit traversal for [§33](docs/Cyclic.md) is a separate, much longer calculation. For the 472-mark result, follow the [enumeration and six final arguments](docs/FortyNine.md). For example, run

~~~sh
make reproduce ONLY="High Eq FortyNine"
~~~

## Citation and authorship

Yeongjun Kim (2026). *Completion, Stability, and Supersaturation in the Zarankiewicz Problem and Finite Projective Planes*. Research report, version 2.0.0, review copy. Include the statement number and, for a calculation, its module and command. The proposed first tag is `v2.0.0`. The year identifies the manuscript. See [citation metadata](CITATION.cff) and [working versions](CHANGELOG.md).

Yeongjun Kim formulated the research objectives and directed the mathematical investigation. He proposed exploring arithmetic tensor geometry and cohomological methods in connection with the Zarankiewicz problem and related questions in finite geometry. These directions contributed to the discovery of structural arguments that avoid exhaustive enumeration. He also proposed combining existing approaches, pursued the generalization of the completion and threshold results to all integers $q\geq 7$, and directed the search for proofs independent of computer-assisted case analysis. He coordinated the independent examination of mathematical arguments and computational methods, as well as the Lean formalization of selected results.

ChatGPT and Codex contributed ideas, proofs, criticism, software, computations, Lean proofs and English writing. The disclosure on printed p. 393 explains the limits of these checks. The report has not undergone external peer review.

## Reuse

The [license schedule](LICENSE.md) identifies the material covered by each instrument. The author's text and documentation use CC BY 4.0, project code and Lean sources use Apache-2.0, and original numerical certificates use CC0-1.0. Third-party materials retain their own terms.
