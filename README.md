# Completion, Stability, and Supersaturation in the Zarankiewicz Problem and Finite Projective Planes

**Yeongjun Kim** · Department of Mathematics Education, Seoul National University · [ORCID 0000-0001-8809-2154](https://orcid.org/0000-0001-8809-2154)

Research report and computational materials · December 2026 manuscript · **Version 2.0.0 for review**

[Read the PDF](results/grid-research-report-v2.pdf) · [Find a proof](docs/index.md) · [Search the statement index](docs/theorem-index.csv) · [Reproduce the calculations](REPRODUCIBILITY.md)

When does a rectangle-free board near the extremal size determine its own regular completion? Take one vertex for each row and each column, and an edge for each mark. A rectangle corresponds to a 4-cycle, so a rectangle-free board is equivalently a $C_4$-free bipartite graph. A regular completion retains all marks and labels, creates no rectangle and gives every row and column the same prescribed degree.

## Main results

Let $q\ge 7$ be an integer, $n=q^2+q+2$ and $P=(q+1)(q^2+q+1)$. Write $z(n)$ for the maximum number of marks on a rectangle-free $n\times n$ board.

- **Completion and classification.** Every such board with at least $P+4$ marks has a unique regular completion of degree $q+1$. For $q\ge 7$, the cited literature gives no example with that many marks. At exactly $P+3$ marks, [Theorem 5.8](paper/sections/Core.tex#L263-L280) classifies all boards into three families. Only one family admits a regular completion.
- **Exact maximum.** For every prime power $q\ge 7$, except possibly when $q$ itself is a prime of the form $4s^2+1$ for some integer $s$, [Section 7](paper/sections/Ext.tex) gives $z(n)=P+3$. The case $q=8$ uses an [external computation](paper/sections/Ext.tex#L240-L258).
- **Yan’s Conjecture 9.3.** The [proof following Theorem 5.1](paper/sections/Core.tex#L53-L62) establishes the conjecture for every integer $q\ge 7$. The interval is empty at order 4. Order 5 follows from [Yan’s exact value](https://doi.org/10.5281/zenodo.23292104) $z(32)=189$, and order 6 from [Yan’s bound](https://doi.org/10.5281/zenodo.23396899) $z(44)\le 303$.

## A degree test for completion

Put $k=q+1$ and $N=q^2+q+1$, so $n=N+1$ and $P=kN$. Start with a rectangle-free $n\times n$ board with $e\ge P+3$ marks. Let $R$ and $S$ count rows and columns of degree below $k$. By [Theorem 5.1](paper/sections/Core.tex#L4-L51), a regular completion exists exactly when

- every row and column has degree at most $k$, and
- $RS\ge kn-e$.

When both tests pass, fill every blank that could individually be marked without creating a rectangle. These insertions work together and give the unique completion.

**What if no regular board exists?** A regular board of side $N+1$ represents a **regular antipodal plane** of order $q$. Each line has one disjoint mate. In a **projective plane** of that order there are $N$ points and every two lines meet. For $q\ge 7$, a rectangle-free board with at least $P+4$ marks exists if and only if a regular antipodal plane of order $q$ exists. The literature cited here gives examples only at orders 2 and 3. [Payne (1972)](https://doi.org/10.1016/0097-3165%2872%2990041-6) conjectured that there are no others. His arithmetic tests apply generally. His [check through order 401](paper/sections/Ext.tex#L50-L66) assumes cyclicity. [Adriaensen, Bamberg and Williford, Corollary 2.9](https://arxiv.org/abs/2611.17855v1) rule out orders 4 through 14. For $q\ge 7$ with no regular board, Theorem 5.4 gives an upper bound of $P+3$ marks. If a projective plane of order $q$ exists as well, this bound is attained.

| What changes at the boundary? | Where to read |
|---|---|
| At $P+4$ marks or more every such input completes. | [Theorem 5.4](paper/sections/Core.tex#L105-L111), p. 29 (PDF 32) |
| At $P+3$ there are three families. Only deletions from a regular board complete. Either failure construction recovers a projective plane of order $q$. | [Theorem 5.8](paper/sections/Core.tex#L263-L280), p. 31 (PDF 34) |
| The largest deficit for which every input completes is at least $q-3$. Equality holds exactly when a projective plane of order $q$ exists. | [Theorem 5.9](paper/sections/Core.tex#L282-L298), p. 31 (PDF 34) |
| At $P+2$ the degree and product tests can both pass on a board that has no completion. | [Example 10.1](paper/sections/Margin.tex#L3-L15), p. 62 (PDF 65) |

## How uneven can the degrees be?

Assume a projective plane of order $q$ exists and a regular antipodal plane of that order does not. These hypotheses hold for every prime power $q\ge 7$ except possibly primes of the form $4s^2+1$ for an integer $s$. Under these hypotheses, [Theorem 7.1](paper/sections/Ext.tex#L17-L48) gives $z(n)=P+3$. The **spread** on each side is its largest degree minus its smallest. Set $L_q=\lceil(q-2)/2\rceil$ and $H_q=1+\lfloor q/2\rfloor$. By [Corollary 7.9](paper/sections/Ext.tex#L305-L354), p. 38 (PDF 41), the exact set of ordered pairs, rows first, is

```math
\lbrace (d,d)\mid d\in\mathbb{Z},\ L_q\le d\le q-2\rbrace
\;\cup\;
\lbrace H_q,\ldots,q\rbrace^{2}.
```

Either side attains $L_q$ exactly for the balanced [bounded modifications](paper/sections/Exceptions.tex#L237-L259), where the part sizes differ by at most one. Both sides then attain it. For example, at $q=8$ the pairs $(4,4)$ and $(5,5)$ occur but $(4,5)$ cannot.

The [literature discussion](paper/sections/Ext.tex#L361-L380) credits Bognár (2024), Bognár and Egyházi (2025), and Héger reporting their joint work (2026) for earlier counterexamples and infinite families concerning nearly regular classes. The abstracts give no spread pairs. Overlap with the full 2025 TDK report remains undetermined because the text was unavailable.

## Other questions and limits

- **Extremal size.** For prime powers $q\ge 7$, [Theorem 7.4](paper/sections/Ext.tex#L131-L183) proves $z(n)=P+3$ by a determinant argument unless $q=8$ or $q$ itself is a prime of the form $4s^2+1$. The argument covers all higher powers of those primes. [The separate proof for order eight](paper/sections/Ext.tex#L240-L258) gives $z(74)=660$ using the external computation in [Adriaensen, Bamberg and Williford, Theorem 2.8](https://arxiv.org/abs/2611.17855v1). [Yan (11 October 2026), Theorem 1.2](https://doi.org/10.5281/zenodo.23292090) gives $z(58)=459$, $z(74)=660$ and $z(92)=913$. At order twelve, $z(158)=2044$ is equivalent to the existence of a projective plane of order twelve.
- **Labelled completions.** [Theorem 9.1](paper/sections/Dist.tex#L21-L56) gives the maximum $\lfloor h/(k-1)\rfloor!$ after $h$ erasures in four specified ranges, provided a regular board of the given size exists. Otherwise the maximum is zero.
- **Rectangles on a 58 by 58 board.** For arbitrary boards with 459 through 472 marks, [Theorem 16.6](paper/sections/High.tex#L452-L475) gives $\lfloor(e-458)^2/4\rfloor$. [Theorem 17.8](paper/sections/Eq.tex#L519-L552) describes every minimizer at 470 and 471. At 472 the minimum is **49**. [Corollary 17.14](paper/sections/Eq.tex#L1407-L1451) exhibits **at least 19** classes even allowing independent row and column permutations and transposition. A complete classification remains open.
- **Lines of order twelve.** Fix 157 points and distinct 13-sets meeting pairwise once. [Theorem 20.9](paper/sections/Plane.tex#L739-L757) gives unique extension for 134 through 157 lines. At 133 lines [Corollary 21.1](paper/sections/Edge.tex#L3-L23) gives a local test and at most two completions. A deficiency-one point forces a unique completion. The report does not prove that all 133-line inputs extend.
- **Triples and signed designs.** [§22](paper/sections/Hyper.tex) separates recognition by link partitions from automatic reconstruction. [§34](paper/sections/Sign.tex) and [§39](paper/sections/Restore.tex) distinguish detecting global classes on a fixed support from extending a partial signing. Neither the order-twelve plane question nor existence of a regular antipodal plane of order seventeen is settled here.

The [reading guide](docs/index.md) covers all seven parts, including recovery from affine and Latin square data and the independent algebraic supplement. The report contains 401 PDF pages (three preliminary pages followed by printed pp. 1–398), 41 sections and 393 numbered statements, including lemmas and examples. The index marks 68 statements as depending directly or indirectly on computations in the package. External inputs are cited separately. These counts carry no claim of priority.

## Related work

[Yan (15 October 2026)](https://doi.org/10.5281/zenodo.23394322) calls a rectangle-free board *capped* when every row and column has degree at most $q+1$. A capped board is *cap-terminal* if no single insertion preserves these bounds and rectangle-freeness. For integers $q\ge4$, with $\Delta=kn-e$, Yan proves completion in [two ranges](paper/front.tex#L185-L204).

- Theorem 1.2 covers $1\le\Delta\le\min\lbrace 60,\lfloor(q-1)/3\rfloor\rbrace$ using finite computations.
- Theorem 1.3 covers $1\le\Delta\le\lfloor(q-1)/3\rfloor$ and $q\ge\Delta+2+\lfloor3(\Delta-2)^2/20\rfloor$ without computation. This range extends beyond 60 at sufficiently large orders.

[Davies, Theorem 1](https://hexagonmath.org/pdf/2612.04037v1) settles Yan’s Conjecture 9.1 by taking $m=q^2$, which yields $z(q^2,N)\le q^3+q^2+1$. Conjecture 9.2 asks for nonexistence of regular antipodal planes for all $q\ge4$ and remains open in general. The completion argument does not assume this conjecture.

**Yan’s Conjecture 9.3** states that no cap-terminal board exists for $(q-1)/3\lt \Delta\le q-3$. For $q\ge7$, the [unnumbered proof after Theorem 5.1](paper/sections/Core.tex#L53-L62) excludes them throughout $1\le\Delta\le q-3$. For a capped board with $e\ge P+3$ marks, [Theorem 5.1](paper/sections/Core.tex#L4-L51) gives just two possible triples for failure of regular completion, $(\Delta,R,S)=(q-2,1,1)$ and $(q-2,2,2)$. In the stated range $\Delta\le q-3$, so neither can occur. Since $\Delta\gt 0$, the completion supplies a new mark whose insertion preserves both degree bounds and rectangle-freeness. This uses neither Davies's bound nor an existence assumption.

<details>
<summary>Orders 4–9 and the assumptions in Yan’s Theorem 9.4</summary>

At $q=4$ the interval is empty. At $q=5$ the sole deficit $2$ requires 190 marks, excluded by [Yan’s result](https://doi.org/10.5281/zenodo.23292104) that $z(32)=189$. At $q=6$, deficits $2$ and $3$ require 306 and 305 marks. The bound $z(44)\lt 305$ suffices. [The first version, Theorem 1.1](https://doi.org/10.5281/zenodo.23396899) gives at most 303. [The revision, §4.1](https://doi.org/10.5281/zenodo.23489149) excludes 305 before establishing the exact value 302. These are external calculations. [Yan’s earlier paper, Lemma 5.2 and pp. 7–11](https://doi.org/10.5281/zenodo.23292090) already treats the whole positive range for $q=7,8,9$.

Yan's $B(q)$ is Conjecture 9.3. Our Theorem B (5.9) describes the threshold for arbitrary admissible boards. For $4\le q\le183$, the [argument of Yan’s Theorem 9.4](paper/front.tex#L232-L243) gives $z(n)=P+3$ with a projective plane, the rectangular bound, $B(q)$ **and** a separate exclusion of a regular board. At deficit zero such a board would have $kn\gt P+3$ marks. Payne's cyclic check cannot supply this exclusion in general.

</details>

At deficit $q-2$, the [triangle construction](paper/sections/Exceptions.tex#L329-L346) in Yan’s Remark 9.6 is the case $a=1$ of [Theorem 2.3](paper/sections/Exceptions.tex#L237-L327). Theorem 5.8 classifies all boundary boards for $q\ge7$. On the rectangle with sides $N+1$ and $N$, [Damásdi, Héger and Szőnyi, Corollary 3.27](https://real.mtak.hu/13977/1/DHSzFIN.pdf#page=19) describe the equality cases at $P+1$ by splitting a point.

<details>
<summary>Related work on ranks, Latin squares and signed designs in Sections 27–28, 31 and 34</summary>

For §§27–28 see [Moorhouse on three directions](https://ericmoorhouse.org/pub/loop1.pdf), [his four-net character sums](https://ericmoorhouse.org/pub/4nets.pdf#page=8) and [Kobayashi's notes](https://github.com/yudaikobayashi/projective-planes-moorhouse-rank-conjecture/tree/5f9615dbcaf10a1fabc7da3808eea0e5f08894ce). [Theorem 28.7](paper/sections/Four.tex#L344-L358) gives ternary rank at least 43 for four directions **inside an affine plane** of order twelve. A general 4-net of order twelve can have [rank 42](paper/sections/Four.tex#L360-L371). Kobayashi's Theorem A assumes the revised rank conjecture. The double cover and the sign condition on 4-cycles in §34 appear in [Biggs and Ito (1980)](https://doi.org/10.1017/S0305004100057303).

[SageMath credits Brendan McKay](https://raw.githubusercontent.com/sagemath/sage/10.10/src/sage/combinat/designs/database.py) with the five squares used in [§31](paper/sections/Latin.tex). [Kobayashi’s exploratory notes, §§2–4](https://github.com/yudaikobayashi/projective-planes-approaches-that-did-not-work/blob/1131a6d1212cee3985319b2012374476af076f34/notes/zero-one-property-and-the-order-12-nets.md) report the ternary ranks in 27.11 and exclude affine extensions for four or more retained directions. They leave triples open. Theorem 31.10 excludes all 35 triples. Theorem 31.6 implies the nonextension part of observation T, which the notes mark as unverified. Proposition 31.12 gives further structure for larger subsets. The proofs use the [local calculations](docs/Latin.md) independently of the notes.

</details>

## Partial Lean formalization

The [Lean companion](lean/README.md) includes the [proof sources](lean/Grid) and [entry point](lean/Grid.lean) in this repository. A separate AI-assisted audit compared the formal statements with Section 5. The packaged proofs were rebuilt and checked after extraction. Use `import Grid` for the full library, `import Grid.Main.Criterion` for the degree test or `import Grid.Main.Yan` for the insertion result.

For $q\ge7$, the proofs cover the degree criterion and unique completion formula of Theorem 5.1, Theorem 5.4, the full boundary classification of Theorem 5.8, and the threshold bound and equality criterion of Theorem 5.9. At $P+3$ exactly one of three construction types applies. The construction witnesses need not be unique. Only the deletion type admits a regular completion, which is unique. Lean also proves Yan’s Conjecture 9.3 for $q\ge7$. The criterion and Yan proofs are independent of Davies’s results. The full classification uses Davies’s Theorems 1 and 2 through the long-axis case and reaches Theorem 3 transitively through Theorem 1. The ordered degree spreads, minimum and equality cases of Corollary 7.9 remain unformalized. The computational certificates are outside the Lean checks. See the [scope guide](lean/SCOPE.md).

Use `make integrity` with the matching manifest on a clean distribution before building. Copy the `lean/` directory to a separate location for the [Lean checks](lean/README.md#replay-from-an-extracted-copy). Local Lake files are outside the distributed inventory.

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

Yeongjun Kim (2026). *Completion, Stability, and Supersaturation in the Zarankiewicz Problem and Finite Projective Planes*. Research report, version 2.0.0, review copy. <https://github.com/yeongjun-math/zarankiewicz-grid>

Include the statement number and, for a calculation, its module and command. The year identifies the manuscript. See [citation metadata](CITATION.cff) and [working versions](CHANGELOG.md).

Yeongjun Kim set the research objectives and designed the investigation. He proposed exploring arithmetic tensor geometry and cohomological methods, combining approaches, and seeking structural proofs that avoid exhaustive case analysis. He pursued the extension of the completion and threshold results to every integer $q\ge7$ and coordinated the mathematical and computational checks and the Lean formalization of selected results.

ChatGPT and Codex contributed mathematical ideas, developed and critiqued proofs, wrote and ran programs, produced Lean proofs, and drafted and revised the English text. The records do not attribute each proof step to an individual. Separate AI-assisted checks can share errors. Replaying a calculation checks the implementation on the stated inputs. It does not establish that the reduction covers every case. The report has not undergone external peer review. The author does not claim to have personally checked or rederived every proof.

See [Author contributions, AI use and verification](paper/back.tex#L134-L161) on printed p. 394 (PDF 397).

## Reuse

The [license schedule](LICENSE.md) identifies the material covered by each instrument. The author's text and documentation use CC BY 4.0, project code and Lean sources use Apache-2.0, and original numerical certificates use CC0-1.0. Third-party materials retain their own terms.
