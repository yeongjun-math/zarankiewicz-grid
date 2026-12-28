# What the Lean statements establish

The numbering follows Yeongjun Kim, *Completion, Stability, and Supersaturation in the Zarankiewicz Problem and Finite Projective Planes*, version 2.0.0. The [source and replay instructions](README.md) identify this formalization. It covers selected statements in Section 5, including **all three families of Theorem 5.8** and **Yan’s Conjecture 9.3 for `q ≥ 7`**. The degree-spread classification in **Corollary 7.9 is unformalized**.

## Objects and hypotheses

Let `q ≥ 7` be an integer. Write `k = q + 1`, `N = q² + q + 1`, `n = N + 1` and `P = kN`. Then `kn = P + k`. An admissible board `A : Board (n q)` is a set of `e` marked cells on two fixed sets of `n` labels. The predicate `Free A` says distinct rows share at most one marked column.

- [Basic definitions](Grid/Core/Basic.lean) give `Bounded k A` when every row and column has degree at most `k`. A regular completion `B` contains all marks of `A`, is free and has degree `k` on both axes. A plane of order `q` is a regular board of degree `k` on `N` labels per side with exactly one common neighbor for each distinct pair on either side. `HasPlane q` asserts its existence.
- [Deficits](Grid/Core/Defect.lean) use `e + δ = kn` for the actual total deficit, written `Δ` by Yan. The numbers `R,S` count deficient rows and columns. The [set `Z A`](Grid/Core/Path.lean) consists of blanks whose endpoints have no three-edge path between them.

## Manuscript correspondence

| Statement and printed page | Lean declarations | Conclusion |
| --- | --- | --- |
| **5.1** · Degree criterion, p. 28 | [Grid.Criterion](Grid/Main/Criterion.lean), `Grid.completes_iff_degree`, `Grid.completes_iff_max` | At `e ≥ P + 3` a completion exists iff both caps hold and `kn ≤ e + RS`. Any completion equals `A ∪ Z A` and is unique. The alternate test keeps both caps and requires `max(R,S) ≥ 3` at equality. |
| **5.1** · Equivalent conditions | [Grid.BCore](Grid/Induction/Results.lean), [Grid.Drow_iff](Grid/Exception/Results.lean) | Under the caps and `1 ≤ δ ≤ k − 3`, completion, nonsaturation, `δ ≤ RS` and exclusion of the two exceptions are equivalent. For condition (D), orient so `S ≤ R`. |
| **Yan 9.3** · Proof following 5.1, p. 28 | [Grid.exists_capped_insert and Grid.Yan93](Grid/Main/Yan.lean) | On a capped admissible board, one legal insertion exists for `1 ≤ Δ ≤ q − 3`. This proves the conjectured exclusion of cap-terminal boards for `q ≥ 7`. |
| **5.4** · Theorem A, p. 29 | [Grid.CAunique and Grid.CA](Grid/Main/CorollaryA.lean) | At `e ≥ P + 4` a unique completion exists without assuming degree caps. In threshold notation, `Good q (q − 3)` holds. |
| **5.8** · Boundary classification, p. 31 | [Grid.Class3, Grid.Class3_cases and Grid.Class3_iff](Grid/Classes/Results.lean) | At `e = P + 3` exactly one of the three constructions applies. Conversely, every allowed construction is admissible and has this size. |
| **5.9** · Theorem B, p. 31 | [Grid.Boundary, Grid.good_of_not_hasPlane, Grid.CB and Grid.exact_iff_greatest](Grid/Main/Results.lean) | Failure at `P + 3` implies `HasPlane q`. Absence of a plane gives `Good q (q − 2)`. The equality criterion is `Exact q (q − 3) ↔ HasPlane q`. |

In 5.1 the two exceptional triples `(δ,R,S)` are `(k − 3,1,1)` and `(k − 3,2,2)`. Condition (D) bounds each deficient row’s deficit plus its number of marks in deficient columns by `S`. At deficit zero the caps give [regularity](Grid/Induction/Completion.lean). [Grid.Forced](Grid/Paths/Forced.lean) identifies a completion once it exists.

## Theorem 5.8 · What is unique

For an admissible board with exactly `P + 3` marks, the hypotheses of `Grid.Class3` require neither a prior failure of completion nor a plane or degree bound. It proves exhaustiveness and pairwise exclusion. `Grid.Class3_cases` gives each test below as an equivalence. `Grid.Class3_iff` also proves the reverse direction for the union of the constructions.

| Type in `Grid.Classes` | Construction | Test on the boundary board |
| --- | --- | --- |
| [RegularType](Grid/Classes/Regular.lean) | Delete any `k − 3` marks from a free regular board. Deletions may share endpoints. | There is a unique regular completion. On the given labels the erased set is `Z A`. |
| [LongType](Grid/Classes/PlaneCut.lean) | Split at a nonincident line and point of a plane of order `q`. | At least one cap fails. There is one long row and one long column, both of degree `q + 2`, with their common cell blank. |
| [ModifiedType](Grid/Classes/Disjoint.lean) | Modify one line and one point of a plane of order `q` using the [edit construction](Grid/Classes/Edit.lean). | Both caps hold and there is no regular completion. |

[Realizes](Grid/Classes/Transport.lean) allows independent row and column bijections and transposition. [The three types](Grid/Classes/Disjoint.lean) are invariant under both operations. **The type is unique.** A plane, numbering, choice of pieces or other construction witness need not be unique. The theorem does not enumerate isomorphism classes or guarantee that every type occurs at every order.

- **Splits.** With a common direction the two [pieces](Grid/Classes/Pieces.lean) may be chosen independently. A selected piece or its remainder may be empty. For different directions the selected pieces must both be nonempty and avoid every matching edge between them. The [alignment](Grid/Classes/Alignment.lean) uses a single permutation of the paired slots. [LongType.iff_plane](Grid/Classes/PlaneCut.lean) connects the coordinate construction to an actual plane.
- **Modifications.** [Restoration.reconstruct](Grid/Classes/RestoreEdit.lean) recovers the board cell by cell. [ModifiedAt.complement and ModifiedAt.normalize](Grid/Classes/Normalize.lean) exchange sizes `a` and `q − a`, with `1 ≤ a ≤ q − 1` before normalization. The endpoint `h = 0` restores size `q − 1` and also admits size `1`. The normalized range is `1 ≤ a ≤ ⌊q/2⌋`. [Endpoint lemmas](Grid/Classes/Endpoints.lean) cover the two forms. The separate audit checked uniqueness of the normalized number as a further consequence. That auxiliary proof is outside the packaged API.

### Corollary 7.9 · Outside the formalization

[Profiles.lean](Grid/Classes/Profiles.lean) gives degree and deficit formulas for the three types. Corollary 7.9 considers extremal boards when a plane of order `q` exists and a regular antipodal plane of that order does not. Its ordered pairs of row and column spreads (maximum minus minimum degree), the minimum on either axis and the characterization of equality by balanced modifications remain **unformalized**. The five profile examples exercise the formulas only.

## Yan’s Conjecture 9.3 · The same blank satisfies both tests

[Grid.CapTerminal](Grid/Main/Yan.lean) rules out every blank whose insertion preserves both `Free` and `Bounded`. Admissibility and the caps on the original board are separate hypotheses. The predicate `Saturated` tests only rectangle-freeness after insertion.

For `1 ≤ Δ ≤ q − 3` one has `e ≥ P + 4`. Under the two caps, `Grid.completes_iff_max` supplies a completion `B`. Since `B ∖ A` has `Δ` marks, inserting one of them keeps the resulting board inside `B`. This gives both caps and admissibility for **the same originally empty cell**. Thus `Grid.Yan93` excludes cap-terminal boards in the interval `(q − 1)/3 < Δ ≤ q − 3`. Lean writes the strict lower bound as `q − 1 < 3 * δ`.

This proof uses neither plane existence nor Davies’s results. It makes no insertion claim at `Δ = 0` or `Δ = q − 2`. Orders below seven, Yan’s Conjecture 9.2, the separate zero-deficit question and computational certificates are outside the claim.

## Threshold and specializations

In 5.9, `Good q d` means every admissible board with `kn ≤ e + d` completes. `Exact q d` means `Good q d` and failure of `Good q (d + 1)`. By `Grid.good_antitone` and `Grid.exact_iff_greatest` this makes `d` the greatest good deficit. [Grid.PlaneWitness](Grid/Plane/Witness.lean) obstructs the next threshold when a plane exists. `Grid.Boundary` proves a separate implication used by 5.9. The package does not define a general maximum function `D(q)` or separately prove that it always exists.

| Order | Board side | Degree | Boundary | Unique completion from | Yan interval for integer Δ |
| --- | --- | --- | --- | --- | --- |
| 7 | 58 | 8 | 459 | 460 | 3, 4 |
| 12 | 158 | 13 | 2044 | 2045 | 4 through 9 |

The [applications](checks/Examples.lean) use these values conditionally. The statements leave the existence of a plane of order 12 and `ZLe 158 2043` undecided.

## Davies’s Theorems 1, 2 and 3

[Grid.Davies.Bridge](Grid/Davies/Bridge.lean) converts incidences to integer matrices while preserving the number of marks and rectangle-freeness. It makes two direct connections to Jason Davies’s *Completing rectangle-free arrays to projective planes* in [the locked PlaneCompletion library](THIRD-PARTY.md).

| Direct connection | [Numerical specialization](Grid/Davies/Specialize.lean) |
| --- | --- |
| **Theorem 1** · `Grid.Davies.dv1` calls `PlaneCompletion.Recovery.oneSidedUpper` | With `N` columns and `1 ≤ m ≤ q²` rows the upper bound is `qm + q² + 1`. |
| **Theorem 2** · `Grid.Davies.dv2minus` calls `dv1` and `PlaneCompletion.Recovery.affineEquality` | It uses only the necessary order condition. For `m = q² − 1`, equality in the first bound would force `q = (q² + 1 − m)² = 4`. Since `q ≥ 7` the bound improves to `kq² − q`. |

**Theorem 3 is a transitive dependency.** In PlaneCompletion the proof path is `Recovery.oneSidedUpper → Recovery.oneSidedDichotomy → Recovery.oneSidedThreshold → Recovery.allColumns → oneSidedCompletion`. The last declaration is `PlaneCompletion.oneSidedCompletion`. It enters through Theorem 1. The `affineEquality` proof alone does not reach it. These are proved results in the dependency.

| Starting declarations | Davies results reached |
| --- | --- |
| `Criterion`, `completes_iff_max`, `exists_capped_insert`, `Yan93` | None |
| `CAunique`, `CA` | Theorem 1 and transitively 3 |
| `Boundary`, `good_of_not_hasPlane`, `CB` | Theorems 1 and 2 and transitively 3 |
| `Class3`, `Class3_cases`, `Class3_iff` | Theorems 1 and 2 and transitively 3 through [LongType.of_unbounded and LongType.of_row](Grid/Classes/LongRestore.lean) |
| `Classes.exclusive`, `Classes.sound`, `Classes.ModifiedType.of_failure` | None |

The [graph check](checks/dependencies.py) follows actual type and body references. Removing the two edges from `LongType.of_row` to `dv1` and `dv2minus` in the in-memory graph cuts every classification path to PlaneCompletion. The isolated criterion and Yan imports contain 68 and 69 Grid modules respectively and no PlaneCompletion modules.
