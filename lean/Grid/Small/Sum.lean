module

public import Grid.Small.Mate

/-! Direct 14 §3.4. Mutual avoidance forces too much deficit away from both rows. -/

public section

namespace Grid.Small

open Finset

variable {q δ : ℕ} {A : Board (n q)} {i j : Fin (n q)}

/-- On a subset of i disjoint from j, reserve both deficits in the sum.
Every other row has at most one incidence with this subset. -/
theorem sum_away (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hne : i ≠ j) {W : Finset (Fin (n q))}
    (hWi : W ⊆ row A i) (hWj : ∀ w ∈ W, w ∉ row A j) :
    (∑ w ∈ W, (F q A w - u q A i)) + u q A i + u q A j ≤ δ := by
  let T := (univ.erase i).erase j
  have hsum : (∑ w ∈ W, (F q A w - u q A i)) =
      ∑ l ∈ T, ∑ w ∈ W, if w ∈ row A l then u q A l else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro w hw
    have he : T.filter (fun l => w ∈ row A l) = (col A w).erase i := by
      ext l
      simp only [T, mem_filter, mem_erase, mem_univ, and_true, mem_col, mem_row]
      exact ⟨fun H => ⟨H.1.2, H.2⟩, fun H =>
        ⟨⟨fun e => hWj w hw (mem_row.mpr (e ▸ H.2)), H.1⟩, H.2⟩⟩
    rw [← sum_filter, he]
    exact (eq_sub_of_add_eq (sum_erase_add _ _ (mem_col.mpr (mem_row.mp (hWi hw))))).symm
  have hle : (∑ w ∈ W, (F q A w - u q A i)) ≤ ∑ l ∈ T, u q A l := by
    rw [hsum]
    apply sum_le_sum
    intro l hl
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (W.filter (fun w => w ∈ row A l)).card ≤ 1 := by
      apply le_trans _ (hf i l (mem_erase.mp (mem_erase.mp hl).2).1.symm)
      apply card_le_card
      intro w hw
      exact mem_inter.mpr ⟨hWi (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
    exact mul_le_of_le_one_left (hb.u_nonneg l) (by omega)
  have hI := sum_erase_add univ (u q A) (mem_univ i)
  rw [hd.sum_u] at hI
  have hJ := sum_erase_add (univ.erase i) (u q A) (mem_erase.mpr ⟨hne.symm, mem_univ j⟩)
  unfold T at hle
  omega

private theorem Hyp.no_mutual_ordered (h : Hyp q A δ)
    (hi : i ∈ X q A) (hj : j ∈ X q A) (hne : i ≠ j)
    (hji : ∀ y, Ordinary q A j y → (col A y).erase j ∩ cleanLines q A ⊆ avoidLines A i)
    (hord : J q A i < J q A j ∨ J q A i = J q A j ∧ u q A i ≤ u q A j) : False := by
  obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (h.ordinary_two hj))
  replace hy := mem_ordinaryPoints.mp hy
  have hδ := h.upper
  have hbounds : 3 ≤ (k q : ℤ) - u q A i - u q A j - J q A i ∧
      1 + (J q A i : ℤ) ≤ (k q : ℤ) - S q A + J q A j - 2 - u q A i := by
    have := h.k_min
    have := h.order
    have := h.small
    have := mem_X.mp hj
    have := h.drow i hi
    have := h.drow j hj
    have := h.two_def hi hj hne
    omega
  -- Count the full points of i outside j joined to y.
  let W := ((row A i \ Y q A) \ row A j) \ missedPoints A y
  have hsize : (k q : ℤ) - u q A i - u q A j - J q A i - 2 ≤ W.card := by
    have hc := card_sdiff_add_card_inter (row A i) (Y q A)
    have hs := card_sdiff_add_card_inter (row A i \ Y q A) (row A j)
    have hi : ((row A i \ Y q A) ∩ row A j).card ≤ 1 :=
      (card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))).trans (h.free i j hne)
    have hp := card_le_card_sdiff_add_card (s := (row A i \ Y q A) \ row A j)
      (t := missedPoints A y)
    have hm := hy.card_missedPoints h.free h.bound
    have hu : u q A i = (k q : ℤ) - (row A i).card := rfl
    unfold W J
    omega
  have hWi : W ⊆ row A i := sdiff_subset.trans (sdiff_subset.trans sdiff_subset)
  have hWj : ∀ w ∈ W, w ∉ row A j := fun _ hw => (mem_sdiff.mp (mem_sdiff.mp hw).1).2
  have hpoint (w) (hw : w ∈ W) : 1 + (J q A i : ℤ) ≤ F q A w - u q A i := by
    have hv := h.bound.v_eq_zero (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hw).1).1).2
    have hp := (h.cost (hji y hy) (hWi hw) hv (mem_sdiff.mp hw).2).trans
      (card_le_card sdiff_subset)
    have := Noncollinear h.free (v_eq_zero_iff.mp hv)
    have := hy.clean_other_lower h.free h.bound
    omega
  -- Since W is nonempty, |W| (1 + Jᵢ) ≥ |W| + Jᵢ ≥ k − uᵢ − uⱼ − 2.
  have hl := sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul, mul_add, mul_one] at hl
  have hu := sum_away h.free h.bound h.defect hne hWi hWj
  have hj : (J q A i : ℤ) ≤ (W.card : ℤ) * J q A i :=
    le_mul_of_one_le_left (by omega) (by omega)
  omega

/-- Direct 14 §3.4. Choose the lexicographically smaller (J,u) as the first row. -/
theorem Hyp.no_mutual (h : Hyp q A δ)
    (hi : i ∈ X q A) (hj : j ∈ X q A) (hne : i ≠ j)
    (hij : ∀ x, Ordinary q A i x → (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j)
    (hji : ∀ y, Ordinary q A j y → (col A y).erase j ∩ cleanLines q A ⊆ avoidLines A i) :
    False := by
  by_cases hle : J q A i < J q A j ∨ J q A i = J q A j ∧ u q A i ≤ u q A j
  · exact h.no_mutual_ordered hi hj hne hji hle
  · exact h.no_mutual_ordered hj hi hne.symm hij (by omega)

end Grid.Small
