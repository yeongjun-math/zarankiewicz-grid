module

public import Grid.Small.Mutual
public import Grid.Small.Marking
public import Grid.Small.Boundary
public import Grid.Small.Exact
public import Grid.Small.Simultaneous

/-! Direct 14 §§1–5. Fill all deficient rows from the original incidence relation. -/

public section

namespace Grid

variable {q δ : ℕ} {A : Board (n q)}

namespace Small

/-- Counting at a column gives 0 ≤ 1 + (k−1)v since all row deficits vanish.
Thus v ≥ 0, and the column sum forces equality at every column. -/
theorem columns (hq : 7 ≤ q) (hf : Free A) (hr : ∀ i, rowDeg A i = k q) :
    ∀ p, colDeg A p = k q := by
  have hv (p) : 0 ≤ v q A p := by
    have hF : F q A p = 0 := Finset.sum_eq_zero fun i _ => u_eq_zero_iff.mpr (hr i)
    have hc := hf.card_missedPoints p
    rw [hF, add_zero] at hc
    by_contra hn
    have hk : 8 ≤ k q := Nat.succ_le_succ hq
    have := mul_le_mul_of_nonneg_left (show v q A p ≤ -1 by omega)
      (show 0 ≤ (k q : ℤ) - 1 by omega)
    rw [mul_neg_one] at this
    omega
  have hd : Defect q A 0 := by
    rw [Defect, Nat.add_zero, ← rowSum_eq_e, rowSum]
    simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
      Nat.mul_comm]
  have hs : ∑ p, v q A p = 0 := hd.sum_v
  exact fun p => v_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hv p)).mp hs p (Finset.mem_univ _))

namespace Hyp

variable (h : Hyp q A δ)
include h

theorem common_deficient (i) : commonMissed q A i ⊆ Y q A :=
  (no_marks h h.ordinary h.at_most_one).1 i

theorem unique_clean (j) : (avoidLines A j ∩ cleanLines q A).card ≤ 1 :=
  (no_marks h h.ordinary h.at_most_one).2 j

/-- Direct 14 (4), including the deferred equality. -/
theorem common_bounds (i) :
    u q A i ≤ ((commonMissed q A i).card : ℤ) ∧
    ((commonMissed q A i).card : ℤ) ≤ u q A i + 1 := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp ((Nat.zero_lt_succ 1).trans_le (h.ordinary i))
  have ho := mem_ordinaryPoints.mp hx
  have := ho.card_missedPoints h.free h.bound
  have := Finset.card_le_card ho.common_subset
  exact ⟨h.common_lower h.at_most_one h.unique_clean i, by omega⟩

theorem inter_lower {i x y} (hx : Ordinary q A i x) (hy : Ordinary q A i y) :
    u q A i ≤ ((missedPoints A x ∩ missedPoints A y).card : ℤ) :=
  (h.common_bounds i).1.trans
    (Int.ofNat_le.mpr (Finset.card_le_card (Finset.subset_inter hx.common_subset hy.common_subset)))

theorem exact_size : ∀ i ∈ X q A, ((commonMissed q A i).card : ℤ) = u q A i :=
  h.common_exact h.common_deficient h.unique_clean (fun i => (h.common_bounds i).1)

theorem single {i p} (hp : p ∈ Q q A i) :
    (i,p) ∉ A ∧ kappa A i p = 0 ∧ Free (insert (i,p) A) :=
  single_insert h h.ordinary h.common_deficient h.exact_size hp

theorem simultaneous : Free (filled q A) :=
  free_filled h h.ordinary h.common_deficient h.exact_size

theorem completes : Completes (k q) A (filled q A) := by
  have hr := rowDeg_filled h h.ordinary h.exact_size
  exact ⟨subset_filled q A, h.simultaneous, hr, columns h.hq h.simultaneous hr⟩

end Hyp
end Small

/-- S26. Small support sum, with the vacancy condition only on the row side. -/
theorem Small (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hpos : 1 ≤ δ) (hδ : δ ≤ k q - 3) (hrs : S q A ≤ R q A)
    (hs : R q A + S q A < k q) (hD : Drow q A) :
    ∃ B, Completes (k q) A B := by
  have hk : 8 ≤ k q := Nat.succ_le_succ hq
  have h : Small.Hyp q A δ := ⟨hq, hf, hb, hd, hpos, by omega, hrs, hs, hD⟩
  exact ⟨Small.filled q A, h.completes⟩

end Grid
