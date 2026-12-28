module

public import Grid.Long.Restrict
public import Grid.Paths.Regular
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! From the equality block to the regular square in Appendix A. -/

public section

namespace Grid.Long

open Finset

variable {q : ℕ} {B : Inc (Fin (q ^ 2)) (Fin (N q))}

/-- Apply the strict bound only after deleting the specified row. -/
private theorem row_lower (hq : 7 ≤ q) (dv : DV2minus q)
    (hf : Free B) (he : e B = k q * q ^ 2 + 1) (i : Fin (q ^ 2)) :
    k q ≤ rowDeg B i := by
  let s := univ.erase i
  let t := (univ : Finset (Fin (N q)))
  have hs : Fintype.card ↥s = q ^ 2 - 1 := by simp [s]
  have ht : Fintype.card ↥t = N q := by simp [t]
  let f := Fintype.equivFinOfCardEq hs
  let g := Fintype.equivFinOfCardEq ht
  let D := restrict B s t
  have hdel : e D ≤ k q * q ^ 2 - q := by
    rw [← e_reindex f g D]
    exact dv _ ((free_reindex_iff f g D).mpr (free_restrict hf s t))
  have hsum : e D + rowDeg B i = e B := by
    rw [← rowSum_eq_e B, rowSum]
    simp only [D, e_restrict, t, inter_univ, rowDeg, s]
    exact sum_erase_add _ _ (mem_univ i)
  have hprod : q ≤ k q * q ^ 2 := by
    have hsq : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact (show q ≤ k q from Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hsq)
  rw [he] at hsum
  unfold k at *
  omega

/-- There is one extra mark beyond the row lower bounds. -/
private theorem unique_long (hl : ∀ i, k q ≤ rowDeg B i)
    (he : e B = k q * q ^ 2 + 1) :
    ∃ T, rowDeg B T = q + 2 ∧ ∀ i, i ≠ T → rowDeg B i = k q := by
  obtain ⟨T, hT⟩ : ∃ i, k q < rowDeg B i := by
    by_contra hn
    have hu (i) (_ : i ∈ univ) : rowDeg B i ≤ k q :=
      Nat.le_of_not_lt fun h => hn ⟨i, h⟩
    have hs := sum_le_sum hu
    rw [← rowSum, rowSum_eq_e, he, sum_const, card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul, Nat.mul_comm (q ^ 2)] at hs
    omega
  let w (i : Fin (q ^ 2)) := k q + if i = T then 1 else 0
  have hw (i) (_ : i ∈ univ) : w i ≤ rowDeg B i := by
    by_cases hi : i = T
    · subst i
      simpa [w] using Nat.succ_le_of_lt hT
    · simpa [w, hi] using hl i
  have hsum : ∑ i, w i = ∑ i, rowDeg B i := by
    rw [← rowSum, rowSum_eq_e, he]
    simp [w, sum_add_distrib, Nat.mul_comm]
  have hdeg (i) : w i = rowDeg B i := (sum_eq_sum_iff_of_le hw).mp hsum i (mem_univ _)
  exact ⟨T, by simp [← hdeg, w, k], fun i hi => by simp [← hdeg, w, hi]⟩

/-- At degree q+1 the pencil would miss no point and contain only short
rows. Its paths to the long row would then outnumber its own rows. -/
private theorem col_upper (hq : 7 ≤ q) (hf : Free B)
    (hl : ∀ i, k q ≤ rowDeg B i) {T} (hT : rowDeg B T = q + 2) (p : Fin (N q)) :
    colDeg B p ≤ q := by
  by_contra hn
  have hge : q + 1 ≤ (col B p).card := Nat.lt_of_not_ge hn
  have hm := hf.card_missedPoints_add p
  have hnq : Fintype.card (Fin (N q)) - 1 = (q + 1) * q := by
    rw [Fintype.card_fin, N, Nat.add_sub_cancel, Nat.pow_two, Nat.succ_mul]
  rw [hnq] at hm
  have hlo (i) (_ : i ∈ col B p) : q ≤ rowDeg B i - 1 := by
    have := hl i
    unfold k at this
    omega
  have hs := sum_le_sum hlo
  rw [sum_const, Nat.nsmul_eq_mul] at hs
  have hu : (col B p).card ≤ q + 1 :=
    Nat.le_of_mul_le_mul_right (by omega) (by omega : 0 < q)
  have hd := Nat.le_antisymm hu hge
  rw [hd] at hs
  have hmiss : missedPoints B p = ∅ := card_eq_zero.mp (by omega)
  have hemp : (T, p) ∉ B := by
    intro h
    have heq : ∑ _i ∈ col B p, q = ∑ i ∈ col B p, (rowDeg B i - 1) := by
      rw [sum_const, Nat.nsmul_eq_mul, hd]
      omega
    have := (sum_eq_sum_iff_of_le hlo).mp heq T (mem_col.mpr h)
    omega
  have hpaths := hf.kappa_add_card_missed hemp
  have hdual := hf.transpose.kappa_add_card_missed (mt mem_transpose.mp hemp)
  rw [hmiss, inter_empty, card_empty, hT] at hpaths
  rw [kappa_transpose, rowDeg_transpose, colDeg, hd] at hdual
  omega

/-- Equal side lengths turn opposite degree inequalities into equalities. -/
private theorem regular_of_sandwich {R C : Type} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] {D : Inc R C} (hs : Fintype.card R = Fintype.card C)
    (hr : ∀ i, q ≤ rowDeg D i) (hc : ∀ p, colDeg D p ≤ q) : Regular q D := by
  have hr' (i) (_ : i ∈ univ) : q ≤ rowDeg D i := hr i
  have hc' (p) (_ : p ∈ univ) : colDeg D p ≤ q := hc p
  have he : ∑ _ : R, q = ∑ _ : C, q := by simp [hs]
  have hsum : ∑ i, rowDeg D i = ∑ p, colDeg D p :=
    (rowSum_eq_e D).trans (colSum_eq_e D).symm
  have hrEq := le_antisymm (sum_le_sum hr') (hsum.le.trans ((sum_le_sum hc').trans_eq he.symm))
  have hcEq := hsum.symm.trans (hrEq.symm.trans he)
  exact ⟨fun i => ((sum_eq_sum_iff_of_le hr').mp hrEq i (mem_univ _)).symm,
    fun p => (sum_eq_sum_iff_of_le hc').mp hcEq p (mem_univ _)⟩

/-- Remove the unique long row and its points. Each remaining row loses at
most one mark, so equality of the two degree sums forces it to lose exactly
one. Return to the original orientation and retain the class of each row. -/
theorem regular_core (hq : 7 ≤ q) (dv : DV2minus q)
    (hf : Free B) (he : e B = k q * q ^ 2 + 1)
    (c : Fin (N q) → Fin (q + 2))
    (hc : ∀ i p r, (i,p) ∈ B → (i,r) ∈ B → c p = c r → p = r) :
    ∃ A : Board (q ^ 2 - 1), Free A ∧ Regular q A ∧
      ∃ d : Fin (q ^ 2 - 1) → Fin (q + 2), ∀ i j p,
        (i,p) ∈ A → (j,p) ∈ A → d i = d j → i = j := by
  have hl := row_lower hq dv hf he
  obtain ⟨T, hT, hshort⟩ := unique_long hl he
  have hu := col_upper hq hf hl hT
  let s := univ.erase T
  let t := univ \ row B T
  let D := restrict B s t
  have hs : Fintype.card ↥s = q ^ 2 - 1 := by simp [s]
  have ht : Fintype.card ↥t = q ^ 2 - 1 := by
    unfold t
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, ← rowDeg, hT, N]
    omega
  have hr (i : ↥s) : q ≤ rowDeg D i := by
    have hi := (mem_erase.mp i.property).1
    have hd := hshort i.val hi
    have hcount := card_sdiff_add_card_inter (row B i.val) (row B T)
    have hinter := hf i.val T hi
    unfold D
    rw [rowDeg_restrict]
    have hdif : row B i.val ∩ t = row B i.val \ row B T := by ext; simp [t]
    rw [hdif]
    unfold rowDeg k at hd
    omega
  have hd (p : ↥t) : colDeg D p ≤ q := by
    unfold D
    rw [colDeg_restrict]
    exact (card_le_card inter_subset_left).trans (hu p.val)
  have hreg := regular_of_sandwich (hs.trans ht.symm) hr hd
  let f := Fintype.equivFinOfCardEq ht
  let g := Fintype.equivFinOfCardEq hs
  let A := reindex f g (transpose D)
  refine ⟨A, (free_reindex_iff f g _).mpr (free_restrict hf s t).transpose,
    (regular_reindex_iff f g _).mpr (regular_transpose_iff.mpr hreg),
    fun i => c (f.symm i).val, ?_⟩
  intro i j p
  obtain ⟨x, rfl⟩ := f.surjective i
  obtain ⟨y, rfl⟩ := f.surjective j
  obtain ⟨z, rfl⟩ := g.surjective p
  simp only [A, D, mem_reindex, mem_transpose, mem_restrict, Equiv.symm_apply_apply]
  exact fun hx hy heq => congrArg f (Subtype.ext (hc z.val _ _ hx hy heq))

end Grid.Long
