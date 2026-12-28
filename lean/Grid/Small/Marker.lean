module

public import Grid.Small.Basic

/-! Direct 14 §4.1. A full point missed on a whole row identifies that row,
and a repeated mate produces such a point. -/

public section

namespace Grid.Small

variable {q δ : ℕ} {A : Board (n q)} {i j x y p l r : Fin (n q)}
  (h : Hyp q A δ) (ho : ∀ i, 2 ≤ (ordinaryPoints q A i).card)
  (hm : ∀ i x, Ordinary q A i x → (missedPoints A x \ Y q A).card ≤ 1)

include h in
/-- A clean line through p avoids i as soon as two ordinary points on i miss p. -/
theorem avoid_of_two (hx : Ordinary q A i x) (hy : Ordinary q A i y) (hne : x ≠ y)
    (hxp : p ∈ missedPoints A x) (hyp : p ∈ missedPoints A y)
    (hl : l ∈ col A p ∩ cleanLines q A) : l ∈ avoidLines A i := by
  obtain ⟨hlp, hc⟩ := Finset.mem_inter.mp hl
  obtain ⟨hd, hJ⟩ := mem_cleanLines.mp hc
  obtain ⟨hu, hf⟩ := CleanMate h.free h.bound hd hJ
  obtain ⟨j, hj⟩ := hu.exists
  have hjx := hf j hj p (mem_row.mpr (mem_col.mp hlp)) x (mem_missedPoints.mp hxp).symm
    (v_eq_zero_iff.mp hx.2.1)
  have hjy := hf j hj p (mem_row.mpr (mem_col.mp hlp)) y (mem_missedPoints.mp hyp).symm
    (v_eq_zero_iff.mp hy.2.1)
  have he := h.free.row_eq hne (mem_row.mp hjx) (mem_row.mp hjy) (mem_row.mp hx.1)
    (mem_row.mp hy.1)
  exact avoidLines_symm (he ▸ hj)

include h ho in
theorem marker_inj (hi : p ∈ commonMissed q A i \ Y q A)
    (hj : p ∈ commonMissed q A j \ Y q A) : i = j := by
  have hl := h.clean_lower (h.bound.v_eq_zero (Finset.mem_sdiff.mp hi).2)
  have ha : a q A p ≤ R q A := Finset.card_le_card Finset.inter_subset_right
  have hs := h.small
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < (col A p ∩ cleanLines q A).card by omega)
  have hav : ∀ r, p ∈ commonMissed q A r \ Y q A → r ∈ avoidLines A l := by
    intro r hr
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (ho r)
    have hmiss := mem_commonMissed.mp (Finset.mem_sdiff.mp hr).1
    exact avoidLines_symm (avoid_of_two h (mem_ordinaryPoints.mp hx) (mem_ordinaryPoints.mp hy)
      hne (hmiss x (mem_ordinaryPoints.mp hx)) (hmiss y (mem_ordinaryPoints.mp hy)) hl)
  obtain ⟨hd, hJ⟩ := mem_cleanLines.mp (Finset.mem_inter.mp hl).2
  exact (CleanMate h.free h.bound hd hJ).1.unique (hav i hi) (hav j hj)

include h ho hm in
theorem marker_degree (hi : p ∈ commonMissed q A i \ Y q A) : 2 ≤ a q A p := by
  obtain ⟨hc, hp⟩ := Finset.mem_sdiff.mp hi
  have hv := h.bound.v_eq_zero hp
  by_contra hn
  have ha : (col A p ∩ X q A).card ≤ 1 := by change a q A p ≤ 1; omega
  have hor : ∃ j, Ordinary q A j p := by
    by_cases ht : (col A p ∩ X q A).Nonempty
    · obtain ⟨j, hj⟩ := ht
      exact ⟨j, mem_row.mpr (mem_col.mp (Finset.mem_inter.mp hj).1), hv,
        fun l hl hlj hlp => hlj (Finset.card_le_one_iff.mp ha
          (Finset.mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hlp), hl⟩) hj)⟩
    · have hdeg : (col A p).card = k q := v_eq_zero_iff.mp hv
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (col A p).card by rw [hdeg]; unfold k; omega)
      exact ⟨j, mem_row.mpr (mem_col.mp hj), hv, fun l hl _ hlp =>
        ht ⟨l, Finset.mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hlp), hl⟩⟩⟩
  obtain ⟨j, hj⟩ := hor
  have hsub : ordinaryPoints q A i ⊆ missedPoints A p \ Y q A := by
    intro x hx
    have hx' := mem_ordinaryPoints.mp hx
    exact Finset.mem_sdiff.mpr ⟨mem_missedPoints.mpr
      (mem_missedPoints.mp (mem_commonMissed.mp hc x hx')).symm,
      fun hy => (mem_Y.mp hy).ne hx'.2.1.symm⟩
  exact (show 1 < (ordinaryPoints q A i).card from ho i).not_ge
    ((Finset.card_le_card hsub).trans (hm j p hj))

include h ho in
theorem marker_dirty (hi : p ∈ commonMissed q A i \ Y q A) :
    0 < u q A i + J q A i := by
  obtain ⟨hc, hp⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (ordinaryPoints q A i).card by
    have := ho i
    omega)
  have hmiss : ∀ z ∈ ordinaryPoints q A i, z ∈ row A i ∩ missedPoints A p := by
    intro z hz
    have hz' := mem_ordinaryPoints.mp hz
    exact Finset.mem_inter.mpr ⟨hz'.1,
      mem_missedPoints.mpr (mem_missedPoints.mp (mem_commonMissed.mp hc z hz')).symm⟩
  have hcard := Finset.card_le_card (show ordinaryPoints q A i ⊆ row A i ∩ missedPoints A p from
    fun _ hz => hmiss _ hz)
  have hblank := (mem_missedPoints.mp (mem_commonMissed.mp hc x (mem_ordinaryPoints.mp hx))).2
    i (mem_row.mp (mem_ordinaryPoints.mp hx).1)
  have ha := h.free.avoid_through hblank
  have hn := h.bound.u_nonneg i
  have hv := h.bound.v_eq_zero hp
  by_contra hbad
  have he := Avoidance h.free (u_eq_zero_iff.mp (show u q A i = 0 by omega))
  have he0 := h.bound.E_eq_zero (show J q A i = 0 by omega)
  have hle : (col A p ∩ avoidLines A i).card ≤ (avoidLines A i).card :=
    Finset.card_le_card Finset.inter_subset_right
  have := ho i
  omega

include h ho hm in
/-- Two clean lines with a common mate i meet in a full point missed
by every ordinary point on i. -/
theorem repeated_marker (hl : l ∈ avoidLines A i ∩ cleanLines q A)
    (hr : r ∈ avoidLines A i ∩ cleanLines q A) (hne : l ≠ r) :
    ∃ z ∈ commonMissed q A i \ Y q A, z ∈ row A l ∩ row A r := by
  have hit : ∀ j ∈ avoidLines A i ∩ cleanLines q A, ∀ y, Ordinary q A i y →
      ∃ z ∈ missedPoints A y \ Y q A, z ∈ row A j := by
    intro j hj y hy
    obtain ⟨ha, hc⟩ := Finset.mem_inter.mp hj
    obtain ⟨hd, hJ⟩ := mem_cleanLines.mp hc
    obtain ⟨z, hz, hjz⟩ := hy.hit h.free (mem_fullAvoidLines.mpr ⟨ha, hd⟩)
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hz, Finset.disjoint_left.mp (J_eq_zero_iff.mp hJ) hjz⟩, hjz⟩
  have both : ∀ y, Ordinary q A i y →
      ∃ z ∈ missedPoints A y \ Y q A, z ∈ row A l ∩ row A r := by
    intro y hy
    obtain ⟨z, hz, hlz⟩ := hit l hl y hy
    obtain ⟨w, hw, hrw⟩ := hit r hr y hy
    have he := Finset.card_le_one_iff.mp (hm i y hy) hz hw
    exact ⟨z, hz, Finset.mem_inter.mpr ⟨hlz, he.symm ▸ hrw⟩⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (ordinaryPoints q A i).card by
    have := ho i
    omega)
  obtain ⟨z, hz, hzr⟩ := both x (mem_ordinaryPoints.mp hx)
  refine ⟨z, Finset.mem_sdiff.mpr ⟨mem_commonMissed.mpr ?_, (Finset.mem_sdiff.mp hz).2⟩, hzr⟩
  intro y hy
  obtain ⟨w, hw, hwr⟩ := both y hy
  have he := Finset.card_le_one_iff.mp (h.free l r hne) hzr hwr
  exact he.symm ▸ (Finset.mem_sdiff.mp hw).1

end Grid.Small
