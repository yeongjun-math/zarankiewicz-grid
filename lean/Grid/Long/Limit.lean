module

public import Grid.Long.Restrict
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Cutting off a long row. We keep the equality data for the plane construction. -/

public section
namespace Grid.Long

open Finset
variable {q : ℕ} {A : Board (n q)}

/-- The empty array has no marks. Only the positive case uses the one-sided bound. -/
private theorem outside_bound {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (dv : DV1 q) {D : Inc I J} (hf : Free D)
    (hm : Fintype.card I ≤ q ^ 2) (hn : Fintype.card J = N q) :
    e D ≤ q * Fintype.card I + q ^ 2 + 1 := by
  by_cases h0 : Fintype.card I = 0
  · have := Fintype.card_eq_zero_iff.mp h0
    rw [← rowSum_eq_e]
    simp [rowSum]
  · let f := Fintype.equivFin I
    let g := Fintype.equivFinOfCardEq hn
    have hb : e (reindex f g D) ≤ _ :=
      dv _ (by omega) hm _ ((free_reindex_iff f g D).2 hf)
    rwa [e_reindex] at hb

/-- If one more outside row is lost, its cost is at least two marks and
lengthening the original row compensates for just one. -/
private theorem count_eq {m h t b z : ℕ} (hq : 7 ≤ q) (hl : k q < h)
    (hh : m + h = n q) (ht : t ≤ N q) (hb : b ≤ q * m + q ^ 2 + 1)
    (hz : b + t + h = z) (he : P q + 3 ≤ z) :
    z = P q + 3 ∧ m = q ^ 2 ∧ h = q + 2 ∧ t = N q ∧ b = k q * q ^ 2 + 1 := by
  have hs : P q + 3 = q + 2 + N q + (q * q ^ 2 + q ^ 2 + 1) := by
    simp only [P, k, N, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.pow_two]
    omega
  have hn : n q = q ^ 2 + q + 2 := rfl
  unfold k at hl ⊢
  have hm : m ≤ q ^ 2 := by omega
  have hcost : q * m + 2 * (q ^ 2 - m) ≤ q * q ^ 2 := by
    calc
      _ ≤ q * m + q * (q ^ 2 - m) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2 ≤ q)) _
      _ = _ := by rw [← Nat.mul_add, Nat.add_sub_of_le hm]
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- In the transposed outside block each column remembers where its original row
met the deleted long row. These labels are injective on each block row. -/
theorem block_of_long_row (hq : 7 ≤ q) (dv : DV1 q) (hf : Free A) (he : P q + 3 ≤ e A)
    (L : Fin (n q)) (hl : k q < rowDeg A L) :
    e A = P q + 3 ∧ ∃ B : Inc (Fin (q ^ 2)) (Fin (N q)),
      Free B ∧ e B = k q * q ^ 2 + 1 ∧ ∃ c : Fin (N q) → Fin (q + 2),
        ∀ i p r, (i, p) ∈ B → (i, r) ∈ B → c p = c r → p = r := by
  let s := univ.erase L
  let t := univ \ row A L
  let D := transpose (restrict A s t)
  let a := fun i => (row A i ∩ row A L).card
  have hs : s.card = N q := by
    unfold s
    rw [card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin, n, Nat.add_sub_cancel]
  have ht : t.card + rowDeg A L = n q := by
    unfold t
    rw [rowDeg, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
  have hm : t.card ≤ q ^ 2 := by
    have hn : n q = q ^ 2 + q + 2 := rfl
    unfold k at hl
    omega
  have hD : Free D := (free_restrict hf s t).transpose
  have hb : e D ≤ q * t.card + q ^ 2 + 1 := by
    simpa only [Fintype.card_coe] using
      outside_bound dv hD (by simpa only [Fintype.card_coe] using hm)
        (by simpa only [Fintype.card_coe] using hs)
  have ha : ∀ i ∈ s, a i ≤ 1 := fun i hi => hf i L (mem_erase.mp hi).1
  have hu : (∑ _ ∈ s, 1 : ℕ) = N q := by simp [hs]
  have hsum : (∑ i ∈ s, a i) ≤ N q := (sum_le_sum ha).trans_eq hu
  have hz : e D + (∑ i ∈ s, a i) + rowDeg A L = e A := by
    unfold D
    rw [e_transpose, e_restrict, ← sum_add_distrib, ← rowSum_eq_e, rowSum,
      ← sum_erase_add _ _ (mem_univ L)]
    apply congrArg (· + rowDeg A L)
    apply sum_congr rfl
    intro i _
    unfold t a rowDeg
    rw [← inter_sdiff_assoc, inter_univ, card_sdiff_add_card_inter]
  obtain ⟨hez, hrows, hlong, hsum', hmarks⟩ := count_eq hq hl ht hsum hb hz he
  have hmeet : ∀ i : s, ∃ p : row A L, (i.val, p.val) ∈ A := by
    intro i
    have hone : a i.val = 1 :=
      (sum_eq_sum_iff_of_le ha).mp (hsum'.trans hu.symm) _ i.property
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (row A i.val ∩ row A L).card from
      Nat.lt_of_lt_of_eq Nat.zero_lt_one hone.symm)
    exact ⟨⟨p, (mem_inter.mp hp).2⟩, mem_row.mp (mem_inter.mp hp).1⟩
  obtain ⟨c, hc⟩ := Classical.skolem.mp hmeet
  let f := Finset.equivFinOfCardEq hrows
  let g := Finset.equivFinOfCardEq hs
  let u := Finset.equivFinOfCardEq (show (row A L).card = q + 2 from hlong)
  refine ⟨hez, reindex f g D, (free_reindex_iff f g D).2 hD, (e_reindex f g D).trans hmarks,
    fun p => u (c (g.symm p)), ?_⟩
  intro i p r
  obtain ⟨z, rfl⟩ := f.surjective i
  obtain ⟨x, rfl⟩ := g.surjective p
  obtain ⟨y, rfl⟩ := g.surjective r
  simp only [mem_reindex, D, mem_transpose, mem_restrict, Equiv.symm_apply_apply]
  intro hx hy hxy
  have heq := u.injective hxy
  have hne : z.val ≠ (c x).val := by
    intro h
    exact (mem_sdiff.mp z.property).2 (h.symm ▸ (c x).property)
  exact congrArg g (Subtype.ext (hf.row_eq hne hx (hc x) hy (by rw [heq]; exact hc y)))

/-- A long column is treated by passing to the transpose before making the cut. -/
theorem block_of_unbounded (hq : 7 ≤ q) (dv : DV1 q) (hf : Free A) (he : P q + 3 ≤ e A)
    (hu : ¬ Bounded (k q) A) :
    e A = P q + 3 ∧ ∃ B : Inc (Fin (q ^ 2)) (Fin (N q)),
      Free B ∧ e B = k q * q ^ 2 + 1 ∧ ∃ c : Fin (N q) → Fin (q + 2),
        ∀ i p r, (i, p) ∈ B → (i, r) ∈ B → c p = c r → p = r := by
  by_cases hr : ∀ i, rowDeg A i ≤ k q
  · have hn : ¬ ∀ p, colDeg A p ≤ k q := fun hc => hu ⟨hr, hc⟩
    obtain ⟨p, hp⟩ := not_forall.mp hn
    simpa only [e_transpose] using block_of_long_row hq dv hf.transpose
      (by rwa [e_transpose]) p (by rw [rowDeg_transpose]; exact Nat.lt_of_not_ge hp)
  · obtain ⟨i, hi⟩ := not_forall.mp hr
    exact block_of_long_row hq dv hf he i (Nat.lt_of_not_ge hi)

/-- The upper threshold needs only the first outside-block inequality. -/
theorem limit_of_dv1 (hq : 7 ≤ q) (dv : DV1 q) (hf : Free A) (he : P q + 3 ≤ e A)
    (hu : ¬ Bounded (k q) A) : e A = P q + 3 :=
  (block_of_unbounded hq dv hf he hu).1

end Grid.Long
