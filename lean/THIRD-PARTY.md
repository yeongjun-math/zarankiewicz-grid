# Third-party notices

Grid uses the [Lean 4.37.0 toolchain](lean-toolchain), including Lake and `leanchecker`. The [upstream Lean repository](https://github.com/leanprover/lean4/tree/v4.37.0) supplies the toolchain and its notices separately. This directory contains the Grid sources and verification inputs. It excludes the toolchain, external packages and their build products.

The [Lake manifest](lake-manifest.json) pins the ten packages below. The names follow Lake. Each license link points to the repository’s root license at that exact revision. Original authors and contributors retain their respective rights.

| Package | Relation | Revision | Upstream license |
| --- | --- | --- | --- |
| [projective_plane_completion](https://github.com/jasondavies/projective-plane-completion/tree/80f5875a9f96860021b35f58c4f7abfe086bfe2d) | Direct | `80f5875a9f96860021b35f58c4f7abfe086bfe2d` | [Apache-2.0](https://github.com/jasondavies/projective-plane-completion/blob/80f5875a9f96860021b35f58c4f7abfe086bfe2d/LICENSE) |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) | Direct | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/LICENSE) |
| [plausible](https://github.com/leanprover-community/plausible/tree/a8bf4891aaf66ddc65658bd750547a9bf92d24e9) | Transitive | `a8bf4891aaf66ddc65658bd750547a9bf92d24e9` | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/a8bf4891aaf66ddc65658bd750547a9bf92d24e9/LICENSE) |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/tree/bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c) | Transitive | `bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c` | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c/LICENSE) |
| [importGraph](https://github.com/leanprover-community/import-graph/tree/f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4) | Transitive | `f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4` | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4/LICENSE) |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4/tree/b73b2425e20b658d63cd5ae2ed30be6348834470) | Transitive | `b73b2425e20b658d63cd5ae2ed30be6348834470` | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/b73b2425e20b658d63cd5ae2ed30be6348834470/LICENSE) |
| [aesop](https://github.com/leanprover-community/aesop/tree/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2) | Transitive | `ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2` | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2/LICENSE) |
| [Qq](https://github.com/leanprover-community/quote4/tree/18f91fdfbd847b5caa9f53cab0431d61a070bb7e) | Transitive | `18f91fdfbd847b5caa9f53cab0431d61a070bb7e` | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/18f91fdfbd847b5caa9f53cab0431d61a070bb7e/LICENSE) |
| [batteries](https://github.com/leanprover-community/batteries/tree/18769424d1fbdc9c879be31a1c59d2f3aa5622b1) | Transitive | `18769424d1fbdc9c879be31a1c59d2f3aa5622b1` | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/18769424d1fbdc9c879be31a1c59d2f3aa5622b1/LICENSE) |
| [Cli](https://github.com/leanprover/lean4-cli/tree/34f029c3662d55f9d83b8231c636030769aaa555) | Transitive | `34f029c3662d55f9d83b8231c636030769aaa555` | [MIT](https://github.com/leanprover/lean4-cli/blob/34f029c3662d55f9d83b8231c636030769aaa555/LICENSE) |

Jason Davies’s *Completing rectangle-free arrays to projective planes* supplies the PlaneCompletion proofs. Grid imports `PlaneCompletion.AffineShape` through its [incidence-matrix translation](Grid/Davies/Bridge.lean). See the [dependency discussion](SCOPE.md) for the roles of Davies’s Theorems 1–3. The mathlib community supplies the mathematical library. The MIT notice for Cli credits mhuisi (2021).

The [Grid license schedule](LICENSE) applies to Grid’s own contributions. Upstream terms and notices accompany the respective dependencies.
