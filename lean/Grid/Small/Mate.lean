module

public import Grid.Small.Basic

/-! Direct 14 §3.1. A pencil of clean lines with a common mate. -/

public section

namespace Grid.Small.Hyp

variable {q δ : ℕ} {A : Board (n q)} {i j x y w l : Fin (n q)} (h : Hyp q A δ)
include h

private theorem pencil_nonempty (hx : Ordinary q A i x) :
    ((col A x).erase i ∩ cleanLines q A).Nonempty := by
  have := hx.clean_other_lower h.free h.bound
  have := h.gap
  exact Finset.card_pos.mp (by omega)

private theorem on_mate (hl : l ∈ (col A x).erase i ∩ cleanLines q A)
    (hj : j ∈ avoidLines A l) : missedPoints A x \ Y q A ⊆ row A j := by
  obtain ⟨hlx, hc⟩ := Finset.mem_inter.mp hl
  obtain ⟨hd, hJ⟩ := mem_cleanLines.mp hc
  intro p hp
  obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hp
  exact (CleanMate h.free h.bound hd hJ).2 j hj x
    (mem_row.mpr (mem_col.mp (Finset.mem_erase.mp hlx).2)) p (mem_missedPoints.mp hm)
    (v_eq_zero_iff.mp (h.bound.v_eq_zero hn))

theorem contains (hx : Ordinary q A i x)
    (hm : (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j) :
    missedPoints A x \ Y q A ⊆ row A j := by
  obtain ⟨l, hl⟩ := h.pencil_nonempty hx
  exact h.on_mate hl (avoidLines_symm (hm hl))

theorem mate_ne (hx : Ordinary q A i x)
    (hm : (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j) : i ≠ j := by
  obtain ⟨l, hl⟩ := h.pencil_nonempty hx
  rintro rfl
  exact Finset.disjoint_left.mp (mem_avoidLines.mp (hm hl)).2 hx.1
    (mem_row.mpr (mem_col.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hl).1).2))

/-- Two full points force the unique mate of each clean line to be j. -/
private theorem force {T : Finset (Fin (n q))} (ht : 2 ≤ T.card)
    (hs : T ⊆ missedPoints A x \ Y q A) (hj : T ⊆ row A j) :
    (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j := by
  intro l hl
  obtain ⟨hd, hJ⟩ := mem_cleanLines.mp (Finset.mem_inter.mp hl).2
  obtain ⟨m, hm⟩ := (CleanMate h.free h.bound hd hJ).1.exists
  have he : j = m := by
    by_contra hn
    have := (Finset.card_le_card (Finset.subset_inter hj (hs.trans (h.on_mate hl hm)))).trans
      (h.free j m hn)
    omega
  exact avoidLines_symm (he.symm ▸ hm)

theorem mate (hx : Ordinary q A i x) (hl : 2 ≤ (missedPoints A x \ Y q A).card) :
    ∃ j, (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j := by
  obtain ⟨l, hlx⟩ := h.pencil_nonempty hx
  obtain ⟨hd, hJ⟩ := mem_cleanLines.mp (Finset.mem_inter.mp hlx).2
  obtain ⟨j, hj⟩ := (CleanMate h.free h.bound hd hJ).1.exists
  exact ⟨j, h.force hl (Finset.Subset.refl _) (h.on_mate hlx hj)⟩

/-- The intersection estimate is used here only when t ≥ 2. -/
theorem propagate (hx : Ordinary q A i x) (hl : 3 ≤ (missedPoints A x \ Y q A).card)
    (hm : (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j)
    (hy : Ordinary q A i y) : (col A y).erase i ∩ cleanLines q A ⊆ avoidLines A j := by
  have hxsize := hx.card_missedPoints h.free h.bound
  have ht : 2 ≤ u q A i := by
    have := hl.trans (Finset.card_le_card Finset.sdiff_subset)
    omega
  have hi := mem_X.mpr (show 0 < u q A i by omega)
  have hb : u q A i ≤ (k q : ℤ) - 4 := by
    have := h.drow i hi
    have := h.gap
    omega
  have hc := h.free.common_lower_of_deficient h.bound h.defect h.upper hi hb (Or.inl ht)
  have hT : 2 ≤ (commonMissed q A i \ Y q A).card := by
    have h₁ := Finset.card_sdiff_add_card_inter (missedPoints A x) (Y q A)
    have h₂ := Finset.card_sdiff_add_card_inter (commonMissed q A i) (Y q A)
    have h₃ := Finset.card_le_card
      (Finset.inter_subset_inter hx.common_subset (Finset.Subset.refl (Y q A)))
    omega
  exact h.force hT (Finset.sdiff_subset_sdiff hy.common_subset (Finset.Subset.refl _))
    ((Finset.sdiff_subset_sdiff hx.common_subset (Finset.Subset.refl _)).trans (h.contains hx hm))

/-- Direct 14 (8). Each clean line gives a different missed full point, as
the common centre x is excluded. -/
theorem cost (hm : (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j)
    (hw : w ∈ row A j) (hv : v q A w = 0) (hn : w ∉ missedPoints A x) :
    ((col A x).erase i ∩ cleanLines q A).card ≤ (missedPoints A w \ Y q A).card := by
  apply h.free.pencil_le (Finset.inter_subset_left.trans (Finset.erase_subset _ _))
    (fun hx => hn (mem_missedPoints.mpr (mem_missedPoints.mp (Finset.mem_sdiff.mp hx).1).symm))
  intro l hl
  obtain ⟨hd, hJ⟩ := mem_cleanLines.mp (Finset.mem_inter.mp hl).2
  have hhit := h.free.missed_on_avoiding hw (hm hl) hd
  rw [hv] at hhit
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (show 0 < (row A l ∩ missedPoints A w).card by omega)
  obtain ⟨hlp, hwp⟩ := Finset.mem_inter.mp hp
  exact ⟨p, Finset.mem_sdiff.mpr ⟨hwp, Finset.disjoint_left.mp (J_eq_zero_iff.mp hJ) hlp⟩, hlp⟩

end Grid.Small.Hyp
