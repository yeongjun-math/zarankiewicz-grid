module

public import Grid.Large.Basic

/-! Direct 15 §3.1. A strong partner on the dual board and the refinement
of its intersection count when the original line is avoided. -/

namespace Grid.LargeProof

open Finset

variable {q δ : ℕ} {A : Board (n q)} {i x p : Fin (n q)}

/-- The strict part of (A6). Bound the average directly against the
threshold, reserving one unit for each deficient avoiding line. -/
private theorem strong_partner (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hi : i ∈ X q A)
    (hx : Ordinary q A i x) (hE : 0 < E q A i) :
    ∃ p ∈ missedPoints A x, (k q : ℤ) - 1 + u q A i -
      ((avoidLines A i ∩ X q A).card : ℤ) < 2 * r q A i p := by
  by_contra hn
  have hs := sum_le_sum (s := missedPoints A x)
    (f := fun p => (2 : ℤ) * r q A i p)
    (g := fun _ => (k q : ℤ) - 1 + u q A i - ((avoidLines A i ∩ X q A).card : ℤ))
    (fun p hp => le_of_not_gt fun h => hn ⟨p, hp, h⟩)
  rw [← mul_sum, sum_const, nsmul_eq_mul, hx.card_missedPoints hf hb] at hs
  have hc : ((fullAvoidLines q A i).card : ℤ) ≤
      ∑ p ∈ missedPoints A x, (r q A i p : ℤ) := by
    rw [← Nat.cast_sum]
    exact Int.ofNat_le.mpr (hx.cover hf)
  have hu := mem_X.mp hi
  have hm := hd.sum_u_add_outside hb {i}
  rw [sum_singleton] at hm
  have hh := mul_nonneg (show 0 ≤ u q A i - 1 by omega)
    (show 0 ≤ (k q : ℤ) - 3 - u q A i + ((avoidLines A i ∩ X q A).card : ℤ) by omega)
  linarith only [hs, hc, hh, hE, hf.card_fullAvoidLines hb i]

/-- Two distinct full intersections would overdraw the deficit away from i. -/
private theorem one_full_hit (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (he : (i,p) ∉ A)
    (hr : (k q : ℤ) - 1 + u q A i -
      ((avoidLines A i ∩ X q A).card : ℤ) < 2 * r q A i p) :
    ((row A i \ missedPoints A p) \ Y q A).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro z z' hz hz'
  obtain ⟨hm, hy⟩ := mem_sdiff.mp hz
  obtain ⟨hn, hy'⟩ := mem_sdiff.mp hz'
  obtain ⟨hzr, hzm⟩ := mem_sdiff.mp hm
  obtain ⟨hzr', hzm'⟩ := mem_sdiff.mp hn
  by_contra hne
  have h₁ := r_le_F hf he hzr (hb.v_eq_zero hy) hzm
  have h₂ := r_le_F hf he hzr' (hb.v_eq_zero hy') hzm'
  have hs := hf.sum_F_sub_le hb hd (i := i) (s := {z,z'}) (by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hzr
    · exact (mem_singleton.mp ht).symm ▸ hzr')
  rw [sum_insert (by simpa using hne), sum_singleton] at hs
  omega

/-- A full line through x with no other deficient point. Every other
candidate lost to a deficient point spends a different point outside i. -/
private theorem dual_ordinary (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hi : i ∈ X q A)
    (hx : x ∈ row A i ∩ Y q A)
    (hbx : ((col A x ∩ X q A).erase i).card + 3 ≤ J q A i) :
    ∃ j, Ordinary q (transpose A) x j := by
  obtain ⟨hxi, _⟩ := mem_inter.mp hx
  by_contra hn
  have hle : (col A x \ X q A).card ≤ (Y q A \ row A i).card := by
    apply hf.pencil_le sdiff_subset (fun h => (mem_sdiff.mp h).2 hxi)
    intro j hj
    obtain ⟨hjx, hjX⟩ := mem_sdiff.mp hj
    by_contra hnone
    apply hn
    refine ⟨j, ordinary_transpose_iff.mpr ⟨hjx, hb.u_eq_zero hjX, ?_⟩⟩
    intro p hp hpx hjp
    have hni : p ∉ row A i := fun hpi =>
      hpx (hf.col_eq (show j ≠ i from fun h => hjX (h.symm ▸ hi))
        (mem_col.mp hjp) (mem_row.mp hpi) (mem_col.mp hjx) (mem_row.mp hxi))
    exact hnone ⟨p, mem_sdiff.mpr ⟨hp, hni⟩, mem_row.mpr (mem_col.mp hjp)⟩
  have h₁ := card_sdiff_add_card_inter (col A x) (X q A)
  have h₂ := card_sdiff_add_card_inter (Y q A) (row A i)
  rw [inter_comm] at h₂
  rw [card_erase_of_mem (mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hxi), hi⟩)] at hbx
  have hv := hd.v_add_S_le hb x
  unfold v colDeg S at hv
  unfold J at hbx
  omega

/-- Direct 15 (A7). On the dual board count at most one full
intersection. If y avoids i, i is not available as a deficient one. -/
public theorem ordinary_partner (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hi : i ∈ X q A)
    (hx : x ∈ row A i ∩ Y q A)
    (hbx : ((col A x ∩ X q A).erase i).card + 3 ≤ J q A i) :
    ∃ y, (y,x) ∉ A ∧ kappa A y x + (if y ∈ avoidLines A i then 1 else 0) ≤
      ((col A x ∩ X q A).erase i).card + 2 := by
  obtain ⟨j,hj⟩ := dual_ordinary hf hb hd hδ hi hx hbx
  obtain ⟨hxi,hxY⟩ := mem_inter.mp hx
  have hix : i ∈ col A x ∩ X q A := mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hxi), hi⟩
  have hF : 0 < F q A x := by
    have hpos : 0 < a q A x := card_pos.mpr ⟨i, hix⟩
    have := hb.a_le_F x
    omega
  have hbt := bounded_transpose_iff.mpr hb
  have hdt := defect_transpose_iff.mpr hd
  obtain ⟨y, hy, hr⟩ := strong_partner hf.transpose hbt hdt hδ
    (by rwa [X_transpose]) hj (by rwa [E_transpose])
  have he : (x,y) ∉ transpose A := off_row hj.1 hy
  have hey : (y,x) ∉ A := mt mem_transpose.mpr he
  refine ⟨y, hey, ?_⟩
  have hfull := one_full_hit hf.transpose hbt hdt hδ he hr
  rw [row_transpose, missedPoints_transpose, Y_transpose] at hfull
  have hc := hf.kappa_add_card_avoid hey
  unfold colDeg at hc
  have hs := card_sdiff_add_card_inter (col A x) (avoidLines A y)
  have hs' := card_sdiff_add_card_inter (col A x \ avoidLines A y) (X q A)
  split
  · next ha =>
      have hle : (col A x \ avoidLines A y) ∩ X q A ⊆ (col A x ∩ X q A).erase i := by
        intro t ht
        obtain ⟨hm, hX⟩ := mem_inter.mp ht
        obtain ⟨hcol, hn⟩ := mem_sdiff.mp hm
        exact mem_erase.mpr ⟨fun h => hn (h.symm ▸ avoidLines_symm ha), mem_inter.mpr ⟨hcol,hX⟩⟩
      have := card_le_card hle
      omega
  · have hle := card_le_card
      (show (col A x \ avoidLines A y) ∩ X q A ⊆ col A x ∩ X q A from
        inter_subset_inter sdiff_subset (Subset.refl _))
    rw [card_erase_of_mem hix]
    omega

end Grid.LargeProof
