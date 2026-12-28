# Grid · Regular completion of rectangle-free boards

This Lean package gives a degree criterion, a unique completion theorem above the boundary, and a sharp threshold expressed through plane existence. The [scope table](SCOPE.md) maps the statements to the manuscript. The boundary result proves an implication from failure of completion to plane existence. The full classification in Theorem 5.8 and a classification by degree differences remain outside this verification.

Source commit **`6836acf176c42727914ce6bbce689da2bfb6ec5b`**. The library contains 94 Lean files. Its entry point [Grid.lean](Grid.lean) has 16 public imports. Use `import Grid` for the full API or `import Grid.Main.Criterion` for the degree criterion alone.

## Replay from an extracted copy

1. Work in the extracted `lean/` directory. Verify [SHA256SUMS](SHA256SUMS) before building. Use `sha256sum -c SHA256SUMS` on systems without `shasum`.
2. Use [Lean 4.37.0](lean-toolchain) with its bundled Lake and `leanchecker`. Have Git, POSIX sh, awk, sort, cmp, mktemp, Python 3.8 or later and a SHA-256 utility available.
3. Provision the exact dependencies from [lake-manifest.json](lake-manifest.json). For offline replay, copy an independent, matching `.lake/packages` tree with its Git metadata and built dependencies into a fresh extraction. Leave `.lake/build` absent. For a first installation with network access, `lake build` can provision the packages in a separate copy. Keep the lock file unchanged.
4. Run the following commands in the fresh extraction with dependencies ready.

```sh
shasum -a 256 -c SHA256SUMS
export LEAN_NUM_THREADS=1 GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1
sh checks/replay.sh
```

The [script](checks/replay.sh) builds the criterion alone, all three main modules together and the default target with warnings as errors. It then runs `lake build` and checks `Grid.lean` with `-DwarningAsError=true`. For an additional file-by-file check after the build, run

```sh
lake env sh -ec 'for f in Grid.lean Grid/*/*.lean; do lean -DwarningAsError=true "$f"; done'
```

## Reading the results

Each run prints its output directory under `.lake/L00.XXXXXXXX`. A successful run exits with zero after checking all six [reference digests](checks/expected.sha256). The digests depend on the locked toolchain, declaration order and printing options.

| Output | Check |
| --- | --- |
| `inventory.tsv` | [Inventory](checks/Inventory.lean) enumerates 693 module and name pairs under `import Grid` and compares them with the [catalogue](checks/declarations.tsv). |
| `public.log` | `#check` and `#print axioms` for 546 public names in block order. |
| `generated.log` | The same checks for 147 generated names. Only this probe disables `linter.auxLemma`. |
| `author.log` | [Two source theorems](checks/Davies.lean) in Jason Davies's PlaneCompletion library. |
| `dependencies.tsv` | Reachability from 18 general and specialized results, including each starting declaration. |
| `kernel.sorted` | Sorted `lake env leanchecker -v Grid PlaneCompletion` output for 94 Grid and 43 PlaneCompletion modules. |

The counts describe names, including definitions and supporting declarations. [Examples.lean](checks/Examples.lean) separately checks 60 applications with warnings as errors. [dependencies.py](checks/dependencies.py) examines types and bodies, including private and generated constants. It rejects unsafe declarations, new axioms and transitive axioms outside `propext`, `Classical.choice` and `Quot.sound` in the two projects. The kernel replay targets those two projects. It does not recheck all of Mathlib.

## Locked packages

The archive contains the [Lake configuration](lakefile.toml) and lock file. Dependencies and build products are excluded. The license column records the root license of each pinned repository.

| Package | Relation | Commit | License |
| --- | --- | --- | --- |
| [projective_plane_completion](https://github.com/jasondavies/projective-plane-completion/tree/80f5875a9f96860021b35f58c4f7abfe086bfe2d) | Direct | `80f5875a9f96860021b35f58c4f7abfe086bfe2d` | Apache-2.0 |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) | Direct | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` | Apache-2.0 |
| [plausible](https://github.com/leanprover-community/plausible/tree/a8bf4891aaf66ddc65658bd750547a9bf92d24e9) | Transitive | `a8bf4891aaf66ddc65658bd750547a9bf92d24e9` | Apache-2.0 |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/tree/bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c) | Transitive | `bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c` | Apache-2.0 |
| [importGraph](https://github.com/leanprover-community/import-graph/tree/f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4) | Transitive | `f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4` | Apache-2.0 |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4/tree/b73b2425e20b658d63cd5ae2ed30be6348834470) | Transitive | `b73b2425e20b658d63cd5ae2ed30be6348834470` | Apache-2.0 |
| [aesop](https://github.com/leanprover-community/aesop/tree/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2) | Transitive | `ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2` | Apache-2.0 |
| [Qq](https://github.com/leanprover-community/quote4/tree/18f91fdfbd847b5caa9f53cab0431d61a070bb7e) | Transitive | `18f91fdfbd847b5caa9f53cab0431d61a070bb7e` | Apache-2.0 |
| [batteries](https://github.com/leanprover-community/batteries/tree/18769424d1fbdc9c879be31a1c59d2f3aa5622b1) | Transitive | `18769424d1fbdc9c879be31a1c59d2f3aa5622b1` | Apache-2.0 |
| [Cli](https://github.com/leanprover/lean4-cli/tree/34f029c3662d55f9d83b8231c636030769aaa555) | Transitive | `34f029c3662d55f9d83b8231c636030769aaa555` | MIT |

## License

[Apache-2.0](LICENSES/Apache-2.0.txt) covers the code, configuration and verification inputs. [CC BY 4.0](LICENSES/CC-BY-4.0.txt) covers this README and the scope notes. See [LICENSE](LICENSE) for the file boundaries.
