module

public import Grid.Large.Basic

/-! Direct 15 (V1) on a unit line. Only points off the line with no avoiding
line contribute negative terms. Retain an arbitrary set of named terms. -/

namespace Grid.LargeProof
open Finset

variable {q : ℕ} {A : Board (n q)} {i p y : Fin (n q)}

private theorem through_bound (hf : Free A) (hi : u q A i = 1)
    (he : (i,p) ∉ A) (hy : y ∈ links A i p) :
    ∑ b ∈ row A y \ row A i, (((col A b ∩ avoidLines A i).card : ℤ) - 1) ≤
      1 + E q A i + u q A y := by
  let B := row A y \ row A i
  let f := fun b => col A b ∩ avoidLines A i
  have hne : y ≠ i := by
    rintro rfl
    exact he (mem_col.mp (mem_sdiff.mp hy).1)
  have hd : (B : Set _).PairwiseDisjoint f := by
    intro b hb c hc hbc
    apply disjoint_left.mpr
    intro l hl hl'
    obtain ⟨hbl, ha⟩ := mem_inter.mp hl
    have eq := hf.row_eq hbc (mem_col.mp hbl) (mem_col.mp (mem_inter.mp hl').1)
      (mem_row.mp (mem_sdiff.mp hb).1) (mem_row.mp (mem_sdiff.mp hc).1)
    exact (mem_sdiff.mp hy).2 (eq ▸ ha)
  have hsub : B.biUnion f ⊆ avoidLines A i := by
    intro l hl
    obtain ⟨b, _, h⟩ := mem_biUnion.mp hl
    exact (mem_inter.mp h).2
  have hu := card_le_card hsub
  rw [card_biUnion hd] at hu
  have hA := hf.card_avoidLines (q := q) i
  rw [hi, mul_one] at hA
  have hB := card_sdiff_add_card_inter (row A y) (row A i)
  have hh := hf y i hne
  have hdeg : u q A y = (k q : ℤ) - (row A y).card := rfl
  change ∑ b ∈ B, (((f b).card : ℤ) - 1) ≤ _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum]
  unfold B at *
  omega

public theorem v1 (hf : Free A) (hb : Bounded (k q) A) (hi : u q A i = 1)
    (he : (i,p) ∉ A) (hy : y ∈ links A i p) {T : Finset (Fin (n q))}
    (hT : T ⊆ row A y \ row A i) :
    (∑ b ∈ T, ((k q : ℤ) - 1 - v q A b - kappa A i b)) ≤
      1 + E q A i + u q A y + (((row A y \ T) ∩ negPts q A i).card : ℤ) := by
  let B := row A y \ row A i
  let f := fun b => ((col A b ∩ avoidLines A i).card : ℤ) - 1
  have hEq : (∑ b ∈ T, ((k q : ℤ) - 1 - v q A b - kappa A i b)) = ∑ b ∈ T, f b := by
    apply sum_congr rfl
    intro b hb'
    have ha := hf.kappa_add_card_avoid (mt mem_row.mpr (mem_sdiff.mp (hT hb')).2)
    unfold f v
    omega
  have lower : ∀ b ∈ B \ T, -(if b ∈ negPts q A i then (1 : ℤ) else 0) ≤ f b := by
    intro b hb'
    have ho := (mem_sdiff.mp (mem_sdiff.mp hb').1).2
    unfold f
    split
    · omega
    next hn =>
      by_cases hz : (col A b ∩ avoidLines A i).card = 0
      · have hv := hb.v_eq_zero (show b ∉ Y q A from fun hm =>
          hn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm, ho⟩, hz⟩))
        have hc := hf.kappa_add_card_missed (mt mem_row.mpr ho)
        have ha := hf.kappa_add_card_avoid (mt mem_row.mpr ho)
        unfold u at hi
        unfold v at hv
        omega
      · omega
  have hl := sum_le_sum lower
  rw [sum_neg_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hl
  have hh := card_le_card (show ((B \ T).filter (· ∈ negPts q A i)) ⊆
      (row A y \ T) ∩ negPts q A i from by
    intro b h
    obtain ⟨h₁, h₂⟩ := mem_filter.mp h
    obtain ⟨hb', hn⟩ := mem_sdiff.mp h₁
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hb').1, hn⟩, h₂⟩)
  have hu : ∑ b ∈ B, f b ≤ 1 + E q A i + u q A y := through_bound hf hi he hy
  have hs := sum_sdiff (f := f) hT
  rw [hEq]
  change (∑ b ∈ B \ T, f b) + (∑ b ∈ T, f b) = ∑ b ∈ B, f b at hs
  omega

public theorem v1_sum (hf : Free A) (hb : Bounded (k q) A) (hi : u q A i = 1)
    (he : (i,p) ∉ A) (hp : p ∉ negPts q A i)
    {L : Finset (Fin (n q))} (hL : L ⊆ links A i p) :
    (L.card : ℤ) * ((k q : ℤ) - 2 - v q A p - kappa A i p - E q A i) ≤
      (∑ y ∈ L, u q A y) + ((negPts q A i).card : ℤ) := by
  let f := fun y => (row A y \ {p}) ∩ negPts q A i
  have hd : (L : Set _).PairwiseDisjoint f := by
    intro y hy z hz hne
    apply disjoint_left.mpr
    intro b h₁ h₂
    have hby := (mem_sdiff.mp (mem_inter.mp h₁).1).1
    have hbz := (mem_sdiff.mp (mem_inter.mp h₂).1).1
    have heq := hf.col_eq hne (mem_row.mp hby) (mem_row.mp hbz)
      (mem_col.mp (mem_sdiff.mp (hL hy)).1) (mem_col.mp (mem_sdiff.mp (hL hz)).1)
    exact hp (heq ▸ (mem_inter.mp h₁).2)
  have hc := card_le_card (show L.biUnion f ⊆ negPts q A i from
    biUnion_subset.mpr fun _ _ => inter_subset_right)
  rw [card_biUnion hd] at hc
  have h : ∀ y ∈ L, (k q : ℤ) - 2 - v q A p - kappa A i p - E q A i ≤
      u q A y + ((f y).card : ℤ) := by
    intro y hy
    have hs := v1 hf hb hi he (hL hy) (T := {p}) (singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨mem_row.mpr (mem_col.mp (mem_sdiff.mp (hL hy)).1), mt mem_row.mp he⟩))
    rw [sum_singleton] at hs
    unfold f
    omega
  have hs := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← Nat.cast_sum] at hs
  omega

end Grid.LargeProof
