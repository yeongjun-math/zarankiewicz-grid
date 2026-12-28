# Reproducing the report and calculations

**Version 2.0.0 · review copy** · [Report](results/grid-research-report-v2.pdf) · [Module list](scripts/modules.txt)

All commands start at the root of the code distribution. No network access, solver, SageMath installation, third-party Python package, database or random seed is required for the report calculations. The section proofs specify which finite conditions matter. Start with the [section guide](docs/index.md) and [statement index](docs/theorem-index.csv). A check can be optional for one statement and essential for another.

## Lean proofs

Copy the entire `lean/` directory to a separate location and follow the [replay instructions](lean/README.md#replay-from-an-extracted-copy) with the pinned dependencies. For integers q ≥ 7 these checks include Theorem 5.8 in both directions and the proof of Yan’s Conjecture 9.3 following Theorem 5.1. Corollary 7.9 remains unformalized. The calculation commands below do not run Lean.

## Environment

The report was typeset on macOS with GNU Make 3.81, pdfTeX 1.40.29 and BibTeX 0.99e from TeX Live 2026. The recorded calculation run used Apple silicon, CPython 3.15.3 and Apple Clang 21.0.0 (clang-2100.4.1.1). Use Python 3.10 or later, with assertions enabled. A Unix-like shell and a C++17 compiler with unsigned 128-bit integers, population count and trailing-zero builtins are needed. Use a single executable name in CXX. The inputs used by these programs are bundled or generated locally. External theorems are cited in the report. Use a writable working directory.

The Python drivers compile into temporary locations. Most C++ builds use -std=c++17 -O3. Super uses -O2. High uses -O2 on short runs and -O3 for reproduction with extra warnings. The exact argument arrays are in the drivers. Integer inequalities, rational reductions and finite field calculations have no numerical tolerance. Source comments and individual notes describe the integer ranges. System resource measurements are approximate and do not enter the proofs.

For typesetting, use a TeX distribution with the standard article class, Latin Modern fonts, geometry, AMS packages, mathtools, booktabs, array, xcolor, enumitem, longtable, microtype, fancyhdr and hyperref. The build uses plain.bst. It runs pdfLaTeX once, BibTeX once, then pdfLaTeX three times with shell escape disabled. See build/main.log and build/main.blg. The result is build/grid-research-report-v2.pdf. Differences between TeX releases can change pagination or PDF bytes.

## Checks on this review copy

The review PDF has 401 pages, including three preliminary pages. Its 393 numbered statements have been checked against the links and page numbers in the index. Of these, 68 have direct or inherited dependencies on the packaged computations. The figures below describe the earlier calculation run on the same programs and certificates.

With `GRID_WORKERS=3`, all 28 modules passed each of test, verify and standard reproduction. Latin completed 57 of 57 jobs in reproduction. FortyNine regenerated 2,107 graph records from 285,462 middle profiles and checked 179 placements on 13 records. The hand arguments in Proposition 17.13 complete the exclusion. This run omitted the separate 63-orbit traversal, external searches and any classification of all minimizers.

## Commands and interpretation

~~~sh
make integrity
make paper
make test
make verify
make reproduce
~~~

* Use a matching manifest for a sealed distribution. Integrity checks both the file inventory and file contents against `SHA256SUMS`. In the complete distribution the 322 manifest entries cover all files except the root `SHA256SUMS` itself and include both the hidden `.gitignore` and the separate Lean manifest. Section exports have their own inventories. The checker ignores only the top-level directories `build/` and `.git/`. Run it before adding files. A trusted copy of the manifest is necessary to establish provenance.
* Paper rebuilds the PDF under `build/` without replacing the supplied PDF under `results/`. To compare the two on the same toolchain use `cmp build/grid-research-report-v2.pdf results/grid-research-report-v2.pdf`. Printed page 1 is page 4 in the supplied PDF.
* Test exercises small positive, negative and format checks. Which tests apply varies by module.
* Verify checks records, witnesses and selected recomputations. Some exclusions require a full traversal. In particular the short Latin check runs six jobs out of 57. An aggregate count alone cannot establish exhaustiveness.
* Reproduce performs all ordinary calculations including the 57 pencil and rank jobs, the finite enumeration for the 472-mark exclusion including the middle range and the distance search for the two triangle squares. It compares outputs to the supplied witnesses or expected totals. One expensive orbit enumeration is separate.
* Full runs reproduce and then the 63-orbit enumeration. Run either make full on a new extraction or the following command after standard reproduction for a full fresh calculation. A nonzero status indicates a failure. A partial range proves only its selected rows.

~~~sh
python3 code/Cyclic/run.py full --jobs 2 --fresh
~~~

## Choosing the evidence for a claim

Use the [CSV index](docs/theorem-index.csv) to find a number and read its statement and proof at the indicated source lines. Follow `dependencies` before selecting `required_modules`. The section guides also cover optional checks. The `ONLY` argument runs exactly the named modules. It does not automatically regenerate inputs supplied by other modules.

| Question | Target or reading path | What to verify |
|---|---|---|
| 5.1, 5.4, 5.8, 5.9 | [§5](paper/sections/Core.tex) and `make verify ONLY=Core` | The proof is mathematical. The separate examples test boundary constructions and deletions. |
| Yan 9.3 and 9.4 | [Introduction](paper/front.tex#L185-L243) and [application of 5.1](paper/sections/Core.tex#L53-L62) | For 9.3 the caps are hypotheses. At q ≥ 7, 5.1 suffices, including the previously treated 7, 8 and 9. The interval is empty at 4. External bounds suffice at 5 and 6, including z(44) < 305. The zero-deficit step in 9.4 needs a separate nonexistence result. |
| 7.4 and order eight | [Prime powers](paper/sections/Ext.tex#L131-L183) and [external inputs](paper/sections/Ext.tex#L240-L258) | The determinant suffices in the stated range of 7.4. Order eight uses the separate biplane computation cited in §7. |
| 7.9 | [Degree spreads](paper/sections/Ext.tex#L305-L354) and [scope](docs/Ext.md) | Read 7.1 and 5.8, then 5.7 and 2.3 for joint realization and equality. The conditional statement uses no local computation. Application at q = 8 uses the external exclusion above. |
| 17.8, 17.9 | `make reproduce ONLY="High Eq"` | Regenerate the 471-mark graphs and check placements. Read the reinsertion argument in [§17](paper/sections/Eq.tex#L519-L566). |
| 17.10, 17.13, 16.6, 17.14 | `make reproduce ONLY="High Eq FortyNine"` | Eq regenerates 17 exterior stars. [FortyNine](docs/FortyNine.md) regenerates the middle list. Verify alone uses stored records. The six contradictions are mathematical. |
| 20.9 and 21.1 | `make reproduce ONLY=Plane` | [Plane](docs/Plane.md) checks numerical exclusions at 134 lines. The test at 133 uses this result. [Partial](docs/Partial.md) also checks the separate comparison in §19. |
| 31.10 and 31.11 | `make reproduce ONLY="Latin Plane"` | Run all 57 Latin jobs. The bound in 31.11 additionally depends on 21.2. |
| 33.2–33.5 | [Cyclic](docs/Cyclic.md) | The 63-orbit traversal is required to independently recreate the exclusion in 33.2. The next three statements inherit it. Standard reproduction checks the distance calculation and the supplied final families. |

The long orbit run described in the report belongs to the earlier working manuscript. A later restart checked saved receipts. No such receipts are distributed. The historical resource figures in the individual notes describe specific runs and may differ from a new run.

## Resources and interruption

As a planning estimate, reserve 2 GiB RAM, 1 GiB working space, about one minute for the tests, several minutes for the short verification and 10 to 30 minutes for standard reproduction on comparable hardware. Allow 1 to 3 hours for the additional serial search. CPU contention, compiler caches, worker count and processor speed affect these times. There are 28 modules. The default driver runs them serially. Set GRID_WORKERS to 2, 3 or 4 to allow concurrent modules with independent scratch directories. Allow extra memory for concurrent compilers. The [FortyNine](docs/FortyNine.md) search regenerates every middle profile and compares the entire graph list. The long orbit search was measured separately. See [Cyclic](docs/Cyclic.md) and [Latin](docs/Latin.md).

Modules can be run separately and restarted at any module boundary. The last successful module is printed. The build directory is disposable. Keep trusted checkpoints outside a fresh extraction when reusing them. The following are examples of partial runs and recovery after interruption.

~~~sh
make verify ONLY="Core Dist Near"
make reproduce ONLY="Rect Trees High Eq FortyNine"
make reproduce ONLY="Partial Plane Hyper"
python3 code/Rank/run.py reproduce 6
python3 code/Latin/run.py reproduce --workers 2 --resume build/latin
python3 code/Cyclic/run.py full --first 1 --last 12 --jobs 2
python3 code/Cyclic/run.py full --jobs 2
~~~

For Latin, repeat the same command with the same resume directory. Omitting --resume requires a fresh run. Cyclic stores a receipt for each completed orbit under build/cyclic and prints whether it was recomputed or reused. Use --fresh for a clean audit. Rank has seven individually repeatable shards indexed by 2 through 8. An interrupted short module can simply be rerun. Use make full without ONLY to cover every module.

## Evidence by result

Each module has a corresponding English note under docs. The module names, in default execution order, are in scripts/modules.txt. On a fresh installation both the data reader and the generator must see the same files. In particular Eq consumes the High graph records, and Transfer uses the generator in Latin. A successful record check depends on the mathematical completeness proof in the cited section. The theorem index distinguishes mathematical proofs from proofs requiring computation, including inherited dependencies. It classifies the work carried out in the report. Published theorems are cited with their hypotheses.

The code contains new implementations. Some integer witnesses and record tables encode mathematical data from earlier calculations. Regeneration tests check their consequences, including the absence of any surviving case where that is required. Ancillary searches for coefficients, the discovery process, and external classification or nonexistence computations cited from the literature are outside the scope of this reproduction.

## Extracting a topic

Use the following command in the complete distribution. Choose an output directory that does not yet exist. The example selects the partial-plane sections by source name. Section numbers work too.

~~~sh
python3 scripts/extract.py build/partial-study Partial Plane Edge
cd build/partial-study
make integrity
make reproduce
~~~

From the original root, `python3 scripts/extract.py build/rectangles 16 17` selects High, Eq and FortyNine along with a list of statements used by those sections.

The resulting directory contains a reading list, source files for the complete report so that cross-references still compile, the selected programs and their code dependencies, and a fresh manifest. This is a study bundle, with the original numbering. The document index refers to the full edition. The individual TeX files in paper/sections are the units for editorial reuse. Before preparing a shorter article, retain every hypothesis and supply any proof or citation on which the selection depends.
