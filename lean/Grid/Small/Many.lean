module

public import Grid.Small.Sum

/-! Direct 14 §3.1. A common mate of the clean lines through an ordinary
point missing two or more full points must itself be deficient. -/

public section

namespace Grid.Small

open Finset

variable {q δ : ℕ} {A : Board (n q)} {i j x : Fin (n q)}

/-- If the mate were full, two full points on it, outside i and joined to x,
would already exhaust the deficit without counting i. -/
private theorem Hyp.three_of_full (h : Hyp q A δ) (hx : Ordinary q A i x)
    (hi : i ∈ X q A) (hj : rowDeg A j = k q)
    (hm : (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j) :
    3 ≤ (missedPoints A x \ Y q A).card := by
  have hne := h.mate_ne hx hm
  let T := (row A j \ Y q A) \ row A i
  have hT : k q ≤ T.card + S q A + 1 := by
    have h₁ := card_le_card_sdiff_add_card (s := row A j) (t := Y q A)
    have h₂ := card_sdiff_add_card_inter (row A j \ Y q A) (row A i)
    have h₃ : ((row A j \ Y q A) ∩ row A i).card ≤ 1 :=
      (card_le_card (inter_subset_inter sdiff_subset
        (Subset.refl _))).trans (h.free j i hne.symm)
    unfold rowDeg at hj
    unfold T S
    omega
  have hcost : ∀ w ∈ T \ missedPoints A x, (k q : ℤ) - S q A - 2 ≤ F q A w := by
    intro w hw
    obtain ⟨hwT, hn⟩ := mem_sdiff.mp hw
    obtain ⟨hwj, hny⟩ := mem_sdiff.mp (mem_sdiff.mp hwT).1
    have hv := h.bound.v_eq_zero hny
    have hc := h.cost hm hwj hv hn
    have hk := hx.clean_other_lower h.free h.bound
    have hf := Noncollinear h.free (v_eq_zero_iff.mp hv)
    have hle : (missedPoints A w \ Y q A).card ≤ (missedPoints A w).card :=
      card_le_card sdiff_subset
    omega
  have hsmall := h.small
  have hord := h.order
  have hone : (T \ missedPoints A x).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro w z hw hz
    by_contra hwz
    have hwT := mem_sdiff.mp (mem_sdiff.mp hw).1
    have hzT := mem_sdiff.mp (mem_sdiff.mp hz).1
    have hsub : ({w, z} : Finset _) ⊆ row A j := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨(mem_sdiff.mp hwT.1).1, (mem_sdiff.mp hzT.1).1⟩
    have ha := sum_away h.free h.bound h.defect hne.symm hsub (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hwT.2
      · rw [mem_singleton.mp hp]
        exact hzT.2)
    rw [sum_insert (by simpa using hwz : w ∉ ({z} : Finset _)), sum_singleton,
      u_eq_zero_iff.mpr hj] at ha
    have := hcost w hw
    have := hcost z hz
    have := mem_X.mp hi
    have := h.upper
    omega
  have hsub : T ∩ missedPoints A x ⊆ missedPoints A x \ Y q A := by
    intro w hw
    obtain ⟨ht, hm'⟩ := mem_inter.mp hw
    exact mem_sdiff.mpr ⟨hm', (mem_sdiff.mp (mem_sdiff.mp ht).1).2⟩
  have := card_le_card hsub
  have := card_sdiff_add_card_inter T (missedPoints A x)
  have := h.gap
  omega

/-- With at least three missed full points, two ordinary points force two
disjoint families of lines avoiding j, too many for a full j. -/
theorem Hyp.mate_def (h : Hyp q A δ) (hx : Ordinary q A i x)
    (hl : 2 ≤ (missedPoints A x \ Y q A).card)
    (hm : (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j) :
    j ∈ X q A := by
  by_contra hnj
  have hj := u_eq_zero_iff.mp (h.bound.u_eq_zero hnj)
  have hi : i ∈ X q A := by
    have hc := hx.card_missedPoints h.free h.bound
    have hle : (missedPoints A x \ Y q A).card ≤ (missedPoints A x).card :=
      card_le_card sdiff_subset
    exact mem_X.mpr (by omega)
  have hthree := h.three_of_full hx hi hj hm
  obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (h.ordinary_two hi)
  replace hy := mem_ordinaryPoints.mp hy
  replace hz := mem_ordinaryPoints.mp hz
  have hu := union_subset (h.propagate hx hthree hm hy) (h.propagate hx hthree hm hz)
  have hdis : Disjoint ((col A y).erase i ∩ cleanLines q A)
      ((col A z).erase i ∩ cleanLines q A) := by
    apply disjoint_left.mpr
    intro l hly hlz
    obtain ⟨hl, hly'⟩ := mem_erase.mp (mem_inter.mp hly).1
    have hlz' := (mem_erase.mp (mem_inter.mp hlz).1).2
    exact hl (h.free.row_eq hyz (mem_col.mp hly') (mem_col.mp hlz')
      (mem_row.mp hy.1) (mem_row.mp hz.1))
  have hcount := card_le_card hu
  rw [card_union_of_disjoint hdis] at hcount
  have hE : E q A j ≤ δ := by
    have := h.defect.sum_v_add_outside h.bound (row A j)
    unfold E
    omega
  have := Avoidance h.free hj
  have := hy.clean_other_lower h.free h.bound
  have := hz.clean_other_lower h.free h.bound
  have := h.upper
  have := h.order
  have := h.small
  omega

end Grid.Small
