# What the Lean statements establish

The numbering follows Yeongjun Kim, *Completion, Stability, and Supersaturation in the Zarankiewicz Problem and Finite Projective Planes*, version 2.0.0, Section 5. The references below identify individual statements in the manuscript. They do not certify the whole manuscript or all of Part I.

## Objects and hypotheses

Take a natural number `q ≥ 7`. Write `k = q + 1`, `N = q² + q + 1`, `n = N + 1` and `P = kN`, so `kn = P + k`. A board `A` is a set of marked cells on two fixed sets of `n` labels. Its size is `e`. The board statements assume `Free A`, meaning that distinct rows share at most one marked column.

* [Basic definitions](Grid/Core/Basic.lean) set `Completes k A B` to mean that `B` contains `A`, is free and has degree `k` on both axes. `HasPlane q` asks for a regular board on `N` labels per side with degree `k` and exactly one common neighbor for each distinct pair on either side.
* [Deficits](Grid/Core/Defect.lean) count deficient rows and columns as `R` and `S`. `Bounded k A` bounds both axes by `k`. An actual deficit `δ` satisfies `e + δ = kn`. The degree criterion uses `kn ≤ e + RS`, avoiding truncated subtraction when an axis is too long.
* [Addable cells](Grid/Core/Path.lean) form `Z A`. These are blanks with no three-edge path between their endpoints. The formula for a completion identifies it on the original labels.

## Manuscript correspondence

| Result | Lean declarations | What follows under the stated hypotheses |
| --- | --- | --- |
| **5.1** · Degree criterion, p. 28 | [Grid.Criterion](Grid/Main/Criterion.lean), `Grid.completes_iff_degree`, `Grid.completes_iff_max` | For `e ≥ P + 3`, a completion exists iff both axes are bounded and `kn ≤ e + RS`. Any completion equals `A ∪ Z A` and is unique. The alternate test keeps both bounds and requires `max(R,S) ≥ 3` at equality `e = P + 3`. |
| **5.1** · Additional equivalences | [Grid.BCore](Grid/Induction/Results.lean), [Grid.Drow_iff](Grid/Exception/Results.lean) | Given boundedness and an actual `1 ≤ δ ≤ k − 3`, completion, nonsaturation, `δ ≤ RS` and exclusion of the two numerical exceptions are equivalent. To include the row condition (D), orient the board so that `S ≤ R`. |
| **5.4** · Theorem A, p. 29 | [Grid.CAunique and Grid.CA](Grid/Main/CorollaryA.lean) | At `e ≥ P + 4` the completion exists and is unique. No degree bound is needed as an input. `CA` gives the existence statement `Good q (q − 3)`. |
| **5.8** · One consequence of the boundary analysis, p. 31 | [Grid.Boundary](Grid/Main/Results.lean), [Grid.LongPlane](Grid/Long/Results.lean), [Grid.Exception.hasPlane](Grid/Restore/Results.lean) | For `e = P + 3`, **if no completion exists**, then `HasPlane q` holds. This covers the obstruction needed for 5.9. |
| **5.9** · Theorem B, p. 31 | `Grid.CA`, [Grid.good_of_not_hasPlane, Grid.CB and Grid.exact_iff_greatest](Grid/Main/Results.lean) | `Good q (q − 3)` gives the lower bound. `Exact q (q − 3) ↔ HasPlane q` gives the equality case. Absence of a plane implies `Good q (q − 2)`. |

In 5.1 the exceptions are `(δ,R,S) = (k − 3,1,1)` and `(k − 3,2,2)`. Condition (D) requires the deficit of each deficient row plus its number of marks in deficient columns to be at most `S`. For zero deficit, [Grid.Defect.regular_of_zero](Grid/Induction/Completion.lean) supplies regularity under the bounds. [Grid.Forced](Grid/Paths/Forced.lean) identifies a given completion. Existence comes from the criterion's separate existence proof.

**Limit of 5.8.** In the unbounded case `LongPlane` gives a plane. In the bounded case `Grid.Bounded.exception_of_failure` gives a numerical exception, and `Grid.Exception.hasPlane` uses `Grid.XShape` and `Grid.XPlane` to recover a plane. The package does not establish the full three-family classification of boundary boards, including exhaustiveness, mutual exclusion, identification up to relabelling and transposition, or all reverse constructions. **It does not certify a classification by degree differences.**

In 5.9, `Good q d` means that every free board satisfying `kn ≤ e + d` has a completion. `Exact q d` combines goodness at `d` with failure at `d + 1`. By `Grid.good_antitone` and `Grid.exact_iff_greatest` this says that `d` is the largest deficit for which `Good q d` holds. The proof uses [Grid.PlaneWitness](Grid/Plane/Witness.lean) to obstruct the next threshold when there is a plane. There is no separately defined maximum function `D(q)` or general existence proof for such a maximum in this correspondence.

## External results used by the proofs

[Grid.Davies.Bridge](Grid/Davies/Bridge.lean) turns incidence sets into integer matrices and supplies the two inputs to [the numerical specialization](Grid/Davies/Specialize.lean) from Jason Davies's *Completing rectangle-free arrays to projective planes*. The two inputs are proved in the pinned PlaneCompletion dependency.

| Input | Source and specialization |
| --- | --- |
| `Grid.Davies.dv1` | `PlaneCompletion.Recovery.oneSidedUpper` assumes `q ≥ 2` and `m ≤ N` and bounds the mass on `m` rows and `N` columns by `qm + max(m,q² + 1)`. For `1 ≤ m ≤ q²` this gives `qm + q² + 1`. |
| `Grid.Davies.dv2minus` | Uses `dv1` and the necessary order condition from `PlaneCompletion.Recovery.affineEquality`. That condition applies when `q ≥ 2`, `2 ≤ m < q²` and the mass reaches `qm + q² + 1`. At `m = q² − 1` equality would force `q = (q² + 1 − m)² = 4`. With `q ≥ 7` the bound improves to `kq² − q`. |

The [dependency check](checks/dependencies.py) follows references in types and proof bodies. For each row it checks the general result and the order 7 and 12 specializations.

| Result family in `Grid` | Reachable Davies inputs |
| --- | --- |
| `Criterion` | Neither. The isolated module imports no Grid.Long, Grid.Davies or PlaneCompletion modules. |
| `CAunique`, `CA` | `dv1` only |
| `Boundary`, `good_of_not_hasPlane`, `CB` | Both |

## Specializations

| Order | Board side | Degree | Criterion starts / boundary | Unique completion guaranteed | Exactness tested |
| --- | --- | --- | --- | --- | --- |
| 7 | 58 | 8 | 459 | 460 | `Exact 7 4 ↔ HasPlane 7` |
| 12 | 158 | 13 | 2044 | 2045 | `Exact 12 9 ↔ HasPlane 12` |

See `Criterion7`, `CAunique7`, `CA7`, `Boundary7`, `good7_of_not_hasPlane` and `CB7` in namespace `Grid`, with corresponding names for 12. These results leave the existence of a plane of order 12 and `ZLe 158 2043` undecided.
