# Grid · Regular completion of rectangle-free boards

For every integer `q ≥ 7`, this package proves the degree criterion and unique completion formula in Theorem 5.1, Theorem 5.4, the full three-family boundary classification in Theorem 5.8 and the threshold bound and equality criterion in Theorem 5.9. It also proves **Yan’s Conjecture 9.3 for `q ≥ 7`** by a single insertion that preserves both degree caps and rectangle-freeness. **Corollary 7.9 remains unformalized**, including the ordered degree spreads, the minimum on either axis and all equality cases.

The [scope guide](SCOPE.md) gives the hypotheses, declarations and dependencies. At the boundary, exactly one construction type applies. Only the deletion type admits a regular completion, and that completion is unique on the given labels. The classification allows different witnesses for the same type.

**Public proof sources** · [Entry point](Grid.lean) · [Modules](Grid) · [Checksums](SHA256SUMS)

The proof sources came from commit `2c283e49698f8302c980db6e7ebd88533f0ed4da` in the private development repository. All files needed to identify the packaged sources are listed in the checksums above.

**Companion to** · Yeongjun Kim, *Completion, Stability, and Supersaturation in the Zarankiewicz Problem and Finite Projective Planes*, version 2.0.0.

The [entry point](Grid.lean) has 18 public imports and reaches all 114 Grid modules. Choose one import according to the result you need.

| Import | Main declarations |
| --- | --- |
| `import Grid` | Full library including `Grid.CAunique`, `Grid.Boundary` and `Grid.CB` |
| `import Grid.Main.Criterion` | `Grid.Criterion` and `Grid.completes_iff_max` |
| `import Grid.Main.Yan` | `Grid.CapTerminal`, `Grid.exists_capped_insert` and `Grid.Yan93` |
| `import Grid.Classes.Results` | `Grid.Class3`, `Grid.Class3_cases` and `Grid.Class3_iff` |

The criterion and Yan proofs are independent of Davies’s results. The full classification reaches Davies’s Theorems 1 and 2 through the long-axis case. The proof of Theorem 1 in the locked dependency also uses Theorem 3 transitively.

## Replay from an extracted copy

Use a fresh, writable copy of `lean/`. Run all commands below **from that directory**. The checks require [Lean 4.37.0](lean-toolchain) with Lake and `leanchecker`, Git, POSIX sh, awk, sort, cmp, mktemp, Python 3.8 or later and either shasum or sha256sum. The Python check uses the standard library.

1. Verify [SHA256SUMS](SHA256SUMS) against the extracted files before building. Use `sha256sum -c SHA256SUMS` if shasum is unavailable.

   ```sh
   shasum -a 256 -c SHA256SUMS
   ```

2. Prepare the [ten locked packages](THIRD-PARTY.md) at the revisions in [lake-manifest.json](lake-manifest.json). For offline use, make an existing, fully built `.lake/packages` tree with matching Git checkouts available at that path in this copy. Keep the extraction’s own `.lake/build` absent. If provisioning from scratch with network access, run `lake build Grid` in a separate copy first. Keep the [configuration](lakefile.toml) and lock file unchanged. The distribution excludes dependencies and build products.

3. With dependencies ready, run the [replay script](checks/replay.sh). The settings below disable Lake cache downloads and restrict Git to local file transport.

   ```sh
   export LAKE_NO_CACHE=1 GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1 GIT_OPTIONAL_LOCKS=0
   export LEAN_NUM_THREADS=2
   sh checks/replay.sh
   ```

The script builds the criterion and Yan modules separately, then the main and classification modules together. It builds the default target with warnings as errors, runs a normal build and checks `Grid.lean` with `-DwarningAsError=true`. A successful run prints a fresh output directory under `.lake/L00.XXXXXXXX`, verifies all six [reference digests](checks/expected.sha256) and exits with status zero. The digests depend on the pinned versions, declaration order and pretty-printing options. Preserve the original digest file when investigating a mismatch.

## What the checks measure

| Output | Verification |
| --- | --- |
| `inventory.tsv` | [Inventory](checks/Inventory.lean) enumerates 1,002 module/name pairs under `import Grid` and compares them with the [catalogue](checks/declarations.tsv). Both the owning module and the name must be under `Grid`. |
| `public.log` | `#check` and `#print axioms` for 710 public names, in catalogue block order. |
| `generated.log` | The same probes for 292 generated names. Only this probe disables `linter.auxLemma`. |
| `author.log` | Types and axioms of the [two directly referenced Davies theorems](checks/Davies.lean). |
| `dependencies.tsv` | Reachability from 41 starting declarations, counting each start and recording which selected dependencies it reaches. |
| `kernel.sorted` | Sorted verbose output from `leanchecker` for 114 Grid and 43 PlaneCompletion modules. The exit status checks kernel acceptance. The digest identifies the replay list. |

[Examples.lean](checks/Examples.lean) runs separately with warnings as errors. Its 92 applications cover 60 core examples, 7 on Yan, 20 on the classification and 5 on degree formulas. The catalogue counts names, including definitions and generated declarations. It is a different inventory from the proof graph.

[The graph check](checks/dependencies.py) opens each imported module with `import all`, including private and generated declarations. It checks 2,292 Grid and 1,177 PlaneCompletion declarations, rejects new axioms and unsafe declarations, and restricts transitive axioms to `propext`, `Classical.choice` and `Quot.sound`. It follows references in types and bodies within the two projects and compares isolated criterion and Yan imports with the full environment. The kernel replay covers the 157 imported modules of these two projects. Unused PlaneCompletion modules, Mathlib and the Lean toolchain are outside that replay.

## Authorship and licensing

Yeongjun Kim directed the research and coordinated the formalization. ChatGPT and Codex contributed to the proofs, checks and documentation. The separate AI-assisted audit addressed selected statements. It provides no external peer review of the report.

See [LICENSE](LICENSE) for the scope of [Apache-2.0](LICENSES/Apache-2.0.txt) and [CC BY 4.0](LICENSES/CC-BY-4.0.txt), and the [third-party notices](THIRD-PARTY.md) for upstream credits and licenses.
