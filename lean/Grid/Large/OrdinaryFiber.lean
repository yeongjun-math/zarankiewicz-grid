module

public import Grid.Large.Basic

/-! Direct 15 §3.1. Count avoiding lines for a whole fiber of the assignment. -/

namespace Grid.LargeProof

open Finset

variable {q δ : ℕ} {A : Board (n q)} {i y : Fin (n q)} {T : Finset (Fin (n q))}

/-- The fiber is disjoint from y. Among the other deficient points on i, at most
one is on y. Reserve a unit of deficit for each point outside y and the fiber. -/
private theorem fiber_reserve (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (ht : y ≠ i) (he : ∀ x ∈ T, (y,x) ∉ A) :
    E q A y + (∑ x ∈ T, v q A x) + J q A i ≤ (δ : ℤ) + T.card + 1 := by
  let D := Y q A \ (row A y ∪ T)
  have hsub : row A i ∩ Y q A ⊆ D ∪ (row A y ∩ row A i) ∪ T := by
    intro x hx
    obtain ⟨hxi, hxY⟩ := mem_inter.mp hx
    by_cases hxT : x ∈ T
    · exact mem_union.mpr (Or.inr hxT)
    apply mem_union.mpr
    left
    by_cases hxy : x ∈ row A y
    · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hxy, hxi⟩))
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr
      ⟨hxY, fun h => (mem_union.mp h).elim hxy hxT⟩))
  have hJ : J q A i ≤ D.card + 1 + T.card := by
    have := card_le_card hsub
    have := card_union_le (D ∪ (row A y ∩ row A i)) T
    have := card_union_le D (row A y ∩ row A i)
    have := hf y i ht
    unfold J
    omega
  have hdisj : Disjoint (row A y) T :=
    disjoint_left.mpr fun x hxy hx => he x hx (mem_row.mp hxy)
  have hv := hd.sum_v_add_outside hb (row A y ∪ T)
  rw [sum_union hdisj, ← E] at hv
  unfold D at hJ
  omega

/-- Erasing i makes the pencils through distinct assigned points disjoint.
The extra unit in (A7) when y avoids i pays for that erasure. -/
private theorem fiber_count (hf : Free A) (hs : T ⊆ row A i ∩ Y q A)
    (hT : ∀ x ∈ T, (y,x) ∉ A ∧ kappa A y x + (if y ∈ avoidLines A i then 1 else 0) ≤
      ((col A x ∩ X q A).erase i).card + 2) :
    (T.card : ℤ) * k q - (∑ x ∈ T, v q A x) -
      (∑ x ∈ T, (((col A x ∩ X q A).erase i).card : ℤ)) - 2 * T.card ≤
      1 + ((k q : ℤ) - 1) * u q A y + E q A y := by
  let L := fun x => (col A x ∩ avoidLines A y).erase i
  have hdisj : (T : Set _).PairwiseDisjoint L := by
    intro x hx z hz hxz
    apply disjoint_left.mpr
    intro j hjx hjz
    exact (mem_erase.mp hjx).1 (hf.row_eq hxz
      (mem_col.mp (mem_inter.mp (mem_erase.mp hjx).2).1)
      (mem_col.mp (mem_inter.mp (mem_erase.mp hjz).2).1)
      (mem_row.mp (mem_inter.mp (hs hx)).1)
      (mem_row.mp (mem_inter.mp (hs hz)).1))
  have hle : ∑ x ∈ T, (L x).card ≤ (avoidLines A y).card := by
    rw [← card_biUnion hdisj]
    exact card_le_card (biUnion_subset.mpr fun _ _ =>
      (erase_subset _ _).trans inter_subset_right)
  rw [← hf.card_avoidLines, mul_comm (2 : ℤ), ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← sum_const, ← sum_const, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine le_trans ?_ (Int.ofNat_le.mpr hle)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨he, hk⟩ := hT x hx
  have hc := hf.kappa_add_card_avoid he
  by_cases ha : y ∈ avoidLines A i
  · rw [ite_eq_left ha] at hk
    have hia : i ∈ col A x ∩ avoidLines A y := mem_inter.mpr
      ⟨mem_col.mpr (mem_row.mp (mem_inter.mp (hs hx)).1), avoidLines_symm ha⟩
    rw [show (L x).card = _ from card_erase_of_mem hia]
    unfold v
    omega
  · rw [ite_eq_right ha] at hk
    have hia : i ∉ col A x ∩ avoidLines A y :=
      fun h => ha (avoidLines_symm (mem_inter.mp h).2)
    unfold L v
    rw [erase_eq_of_notMem hia]
    omega

/-- Direct 15 (A8), dropping the nonpositive term for y avoiding i.
This applies to a singleton as well, even if y is full. -/
public theorem ordinary_fiber (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ + 3 ≤ k q) (hs : T ⊆ row A i ∩ Y q A)
    (hT : ∀ x ∈ T, (y,x) ∉ A ∧ kappa A y x + (if y ∈ avoidLines A i then 1 else 0) ≤
      ((col A x ∩ X q A).erase i).card + 2)
    (ht : y ≠ i) (hj : u q A y < (T.card : ℤ)) :
    ((T.card : ℤ) - u q A y) * ((J q A i : ℤ) + 2) ≤
      (∑ x ∈ T, (((col A x ∩ X q A).erase i).card : ℤ)) + 2 * T.card + 2 := by
  have hc := fiber_count hf hs hT
  have hv := fiber_reserve hf hb hd ht (fun x hx => (hT x hx).1)
  have hJ : J q A i ≤ δ :=
    (card_le_card inter_subset_right : J q A i ≤ S q A).trans (hd.S_le hb)
  have hprod := mul_nonneg (by omega : 0 ≤ (T.card : ℤ) - u q A y - 1)
    (by omega : 0 ≤ (k q : ℤ) - 3 - J q A i)
  have hd' : (δ : ℤ) + 3 ≤ k q := by omega
  linarith only [hc, hv, hprod, hd']

end Grid.LargeProof
