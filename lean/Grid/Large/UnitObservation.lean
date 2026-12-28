module

public import Grid.Local.Intersection

/-! Direct 15 §§1–2. Count the missed points in a full pencil. -/

namespace Grid.LargeProof

open Finset

variable {q δ : ℕ} {A : Board (n q)} {i p y z h : Fin (n q)}

/-- The full intersection case of (A3), retaining every other avoider. -/
public theorem pencil_sum_le (hf : Free A) (hp : Path A i p y z) (hz : v q A z = 0) :
    (k q : ℤ) - kappa A i p - v q A p +
      ((∑ j ∈ ((col A z).erase y).erase i, (col A p ∩ avoidLines A j).card : ℕ) : ℤ) ≤
    1 + F q A p + F q A z - u q A y := by
  obtain ⟨he, hy, hzp, hiz, hyz, hyp⟩ := hp
  let D := (col A z).erase y
  let P := fun j => row A j ∩ missedPoints A p
  let W := fun j => (col A p ∩ avoidLines A j).card
  have hi : i ∈ D := mem_erase.mpr ⟨hy.symm, mem_col.mpr hiz⟩
  have hD : Disjoint D (col A p) := by
    apply disjoint_left.mpr
    intro j hj hjp
    obtain ⟨hne, hjz⟩ := mem_erase.mp hj
    exact hne (hf.row_eq hzp (mem_col.mp hjz) (mem_col.mp hjp) hyz hyp)
  have hpart : (D : Set _).PairwiseDisjoint P := by
    intro j hj l hl hne
    apply disjoint_left.mpr
    intro a hja hla
    have haz := hf.col_eq hne (mem_row.mp (mem_inter.mp hja).1)
      (mem_row.mp (mem_inter.mp hla).1) (mem_col.mp (mem_erase.mp hj).2)
      (mem_col.mp (mem_erase.mp hl).2)
    exact (mem_missedPoints.mp (mem_inter.mp hja).2).2 y hyp (haz.symm ▸ hyz)
  have hm : ∑ j ∈ D, (P j).card ≤ (missedPoints A p).card := by
    rw [← card_biUnion hpart]
    exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  have hsum : (∑ j ∈ D, ((P j).card : ℤ)) + (∑ j ∈ D, u q A j) =
      (∑ j ∈ D, (W j : ℤ)) + D.card * v q A p := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hh := hf.avoid_through (q := q) (show (j,p) ∉ A from
      fun hjp => disjoint_left.mp hD hj (mem_col.mpr hjp))
    exact (add_comm _ _).trans hh.symm
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← sum_erase_add D W hi] at hsum
  have hW : kappa A i p + W i = colDeg A p := hf.kappa_add_card_avoid he
  have hP := hf.card_missedPoints (q := q) p
  have hc : (D.card : ℤ) = (k q : ℤ) - 1 := by
    have hc' : D.card = k q - 1 :=
      (card_erase_of_mem (mem_col.mpr hyz)).trans (congrArg (· - 1) (v_eq_zero_iff.mp hz))
    have hk : 0 < k q := Nat.succ_pos _
    omega
  rw [hc] at hsum
  have hu : (∑ j ∈ D, u q A j) + u q A y = F q A z :=
    sum_erase_add _ _ (mem_col.mpr hyz)
  have hv : v q A p = (k q : ℤ) - colDeg A p := rfl
  change (k q : ℤ) - kappa A i p - v q A p + ((∑ j ∈ D.erase i, W j : ℕ) : ℤ) ≤ _
  omega

public theorem pencil_avoid_le (hf : Free A) (hp : Path A i p y z) (hz : v q A z = 0) :
    (k q : ℤ) - kappa A i p - v q A p ≤ 1 + F q A p + F q A z - u q A y := by
  have := pencil_sum_le hf hp hz
  omega

end Grid.LargeProof
