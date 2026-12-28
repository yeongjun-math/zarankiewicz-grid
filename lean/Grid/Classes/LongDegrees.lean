module

public import Grid.Long.Restrict
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Appendix A with the original labels retained. Count outside degrees in the
original board. Applying the same statement at the long column supplies the
opposite degrees, so the two cuts use the very same line and point. -/

public section
namespace Grid.Classes
open Finset Long

variable {q : ℕ} {A : Board (n q)} {L : Fin (n q)}

/-- All degrees in w survive deletion of L. -/
private theorem outside_sum (w : Finset (Fin (n q))) (hw : ∀ p ∈ w, (L,p) ∉ A) :
    e (restrict A (univ.erase L) w) = ∑ p ∈ w, colDeg A p := by
  rw [← colSum_eq_e,colSum]
  have same (p : ↥w) : col A p.val ∩ univ.erase L = col A p.val := by
    apply inter_eq_left.mpr
    intro i hi
    exact mem_erase.mpr ⟨fun e => hw _ p.property (e ▸ mem_col.mp hi),mem_univ _⟩
  simp only [colDeg_restrict,same,← colDeg.eq_def]
  exact sum_attach w (colDeg A)

/-- Every selection of outside points uses the same N original rows. -/
private theorem outside_block (hf : Free A) (w : Finset (Fin (n q)))
    (hw : ∀ p ∈ w, (L,p) ∉ A) {t : ℕ} (ht : w.card = t) :
    ∃ B : Inc (Fin t) (Fin (N q)), Free B ∧ e B = ∑ p ∈ w, colDeg A p := by
  have he : (univ.erase L).card = N q := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,n,Nat.add_sub_cancel]
  let f := Finset.equivFinOfCardEq ht
  let g := Finset.equivFinOfCardEq he
  exact ⟨_,(free_reindex_iff f g _).mpr (free_restrict hf _ _).transpose,
    by rw [e_reindex,e_transpose,outside_sum w hw]⟩

/-- At the boundary the first estimate is sharp. In particular there are
exactly q² outside points and every other row meets L. -/
private theorem outside_equality (hq : 7 ≤ q) (dv : DV1 q) (hf : Free A)
    (he : e A = P q + 3) (hl : k q < rowDeg A L) :
    rowDeg A L = q + 2 ∧ (∀ i, i ≠ L → ∃ p, (L,p) ∈ A ∧ (i,p) ∈ A) ∧
    (univ \ row A L).card = q ^ 2 ∧
    ∑ p ∈ univ \ row A L, colDeg A p = k q * q ^ 2 + 1 := by
  let w := univ \ row A L
  let s := univ.erase L
  let hits := fun i => (row A i ∩ row A L).card
  have wc : w.card + rowDeg A L = q ^ 2 + q + 2 := by
    rw [show w = univ \ row A L from rfl, rowDeg,card_sdiff_add_card_eq_card (subset_univ _),
      card_univ,Fintype.card_fin]
    rfl
  have hw : ∀ p ∈ w, (L,p) ∉ A := fun _ hp => mt mem_row.mpr (mem_sdiff.mp hp).2
  have count : (∑ p ∈ w, colDeg A p) + (∑ i ∈ s, hits i) + rowDeg A L = P q + 3 := by
    rw [← outside_sum w hw, e_restrict, ← he, ← rowSum_eq_e,rowSum,
      ← sum_erase_add _ _ (mem_univ L), ← sum_add_distrib]
    apply congrArg (· + rowDeg A L)
    apply sum_congr rfl
    intro i _
    unfold w hits rowDeg
    rw [← inter_sdiff_assoc,inter_univ,card_sdiff_add_card_inter]
  have hitub (i) (hi : i ∈ s) : hits i ≤ 1 := hf _ _ (mem_erase.mp hi).1
  have sc : ∑ _i ∈ s, 1 = N q := by
    unfold s
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,n,
      Nat.add_sub_cancel,Nat.nsmul_eq_mul,mul_one]
  have total := (sum_le_sum hitub).trans_eq sc
  have le : w.card ≤ q ^ 2 := by unfold k at hl; omega
  have ub : ∑ p ∈ w, colDeg A p ≤ q * w.card + q ^ 2 + 1 := by
    rcases w.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨B,hB,hb⟩ := outside_block hf w hw rfl
    rw [← hb]
    exact dv _ (card_pos.mpr h) le _ hB
  have eq : P q + 3 = k q * q ^ 2 + 1 + N q + (q + 2) := by unfold P k N; ring
  have full : w.card = q ^ 2 := by
    have cost := Nat.mul_le_mul_right (q ^ 2 - w.card) (show 2 ≤ q by omega)
    rw [Nat.mul_sub q] at cost
    rw [k,Nat.succ_mul] at eq
    omega
  have len : rowDeg A L = q + 2 := by omega
  rw [full] at ub
  rw [k,Nat.succ_mul] at eq
  have allhit : ∑ i ∈ s, hits i = ∑ _i ∈ s, 1 := by omega
  refine ⟨len,?_,full,?_⟩
  · intro i hi
    have hone : hits i = 1 :=
      (sum_eq_sum_iff_of_le hitub).mp allhit _ (mem_erase.mpr ⟨hi,mem_univ _⟩)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < hits i by omega)
    exact ⟨p, mem_row.mp (mem_inter.mp hp).2, mem_row.mp (mem_inter.mp hp).1⟩
  · change ∑ p ∈ w, colDeg A p = _
    rw [k,Nat.succ_mul]
    omega

/-- The strict deletion bound applies to the board on exactly q²−1 remaining
outside points. Equality in the sum leaves a single extra mark. -/
private theorem outside_degrees (hq : 7 ≤ q) (dv : DV2minus q) (hf : Free A)
    {w : Finset (Fin (n q))} (hw : ∀ p ∈ w, (L,p) ∉ A)
    (hc : w.card = q ^ 2) (hs : ∑ p ∈ w, colDeg A p = k q * q ^ 2 + 1) :
    ∃ T ∈ w, colDeg A T = q + 2 ∧ ∀ p ∈ w, p ≠ T → colDeg A p = k q := by
  have lower (p) (hp : p ∈ w) : k q ≤ colDeg A p := by
    obtain ⟨B,hB,hb⟩ := outside_block hf (w.erase p)
      (fun r hr => hw r (mem_erase.mp hr).2) (by rw [card_erase_of_mem hp,hc])
    have ub : e B ≤ k q * q ^ 2 - q := dv B hB
    rw [hb] at ub
    have cost := sum_erase_add w (colDeg A) hp
    have pos : q ≤ k q * q ^ 2 :=
      (Nat.le_succ q).trans (Nat.le_mul_of_pos_right (k q) (Nat.pow_pos (by omega)))
    unfold k at *
    omega
  have mass : ∑ _p ∈ w, k q = k q * q ^ 2 := by simp [hc,mul_comm]
  obtain ⟨T,ht,hl⟩ : ∃ T ∈ w, k q < colDeg A T := by
    by_contra hn
    have hu := sum_le_sum (s := w) (f := colDeg A) (g := fun _ => k q)
      (fun p hp => Nat.le_of_not_lt (fun h => hn ⟨p,hp,h⟩))
    omega
  let need (p) := k q + if p = T then 1 else 0
  have ub (p) (hp : p ∈ w) : need p ≤ colDeg A p := by
    by_cases h : p = T
    · subst p
      simpa [need] using Nat.succ_le_of_lt hl
    · simpa [need,h] using lower p hp
  have eq : ∑ p ∈ w, need p = ∑ p ∈ w, colDeg A p := by
    unfold need
    rw [sum_add_distrib,mass,hs]
    rw [sum_eq_single_of_mem T ht]
    · simp
    · intro p _ hn
      simp [hn]
  have same := (sum_eq_sum_iff_of_le ub).mp eq
  exact ⟨T,ht,by simpa [need,k] using (same T ht).symm,
    fun p hp hn => by simpa [need,hn] using (same p hp).symm⟩

/-- Keep the original long line L, its complementary long point T and the
intersection witnesses. No existence-only plane theorem can supply these labels. -/
theorem long_star (hq : 7 ≤ q) (dv : DV1 q) (minus : DV2minus q)
    (hf : Free A) (he : e A = P q + 3) (hl : k q < rowDeg A L) :
    rowDeg A L = q + 2 ∧ (∀ i, i ≠ L → ∃ p, (L,p) ∈ A ∧ (i,p) ∈ A) ∧
    ∃ T, (L,T) ∉ A ∧ colDeg A T = q + 2 ∧
      ∀ p, p ≠ T → (L,p) ∉ A → colDeg A p = k q := by
  obtain ⟨len,meet,hc,hs⟩ := outside_equality hq dv hf he hl
  have hw : ∀ p ∈ univ \ row A L, (L,p) ∉ A := fun _ hp => mt mem_row.mpr (mem_sdiff.mp hp).2
  obtain ⟨T,hT,hd,hr⟩ := outside_degrees hq minus hf hw hc hs
  exact ⟨len,meet,T,hw _ hT,hd,fun p hn hp =>
    hr p (mem_sdiff.mpr ⟨mem_univ _,mt mem_row.mp hp⟩) hn⟩

end Grid.Classes
