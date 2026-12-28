module

public import Grid.Small.Many

/-! Direct 14 §3.2. The strict upper bound on the full points missed by an ordinary point. -/

public section

namespace Grid.Small

variable {q δ : ℕ} {A : Board (n q)} {i j x : Fin (n q)}

/-- When the row condition is tight, (8) leaves too little deficit for a full
point on the mate outside i to be joined to x. Count the remaining points. -/
private theorem Hyp.mate_J_lower (h : Hyp q A δ) (hx : Ordinary q A i x)
    (hm : (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j)
    (ht : (S q A : ℤ) ≤ u q A i + J q A i) :
    (k q : ℤ) - 2 - u q A i ≤ u q A j + J q A j := by
  have hs : row A j \ Y q A ⊆ (row A j ∩ row A i) ∪ missedPoints A x := by
    intro w hw
    obtain ⟨hwj, hwY⟩ := Finset.mem_sdiff.mp hw
    by_cases hwi : w ∈ row A i
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwj, hwi⟩)
    refine Finset.mem_union_right _ ?_
    by_contra hwx
    have hv := h.bound.v_eq_zero hwY
    have hc := (h.cost hm hwj hv hwx).trans (Finset.card_le_card Finset.sdiff_subset)
    have hp := Noncollinear h.free (v_eq_zero_iff.mp hv)
    have hf := h.defect.F_add_u_le h.bound (mt mem_row.mpr hwi)
    have hl := hx.clean_other_lower h.free h.bound
    have hu := h.upper
    omega
  have hu := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hi := h.free j i (h.mate_ne hx hm).symm
  have hp := hx.card_missedPoints h.free h.bound
  have hj : (row A j \ Y q A).card + J q A j = rowDeg A j :=
    Finset.card_sdiff_add_card_inter _ _
  unfold u at hp ⊢
  omega

/-- Direct 14 §3.2. A large missed set forces a unit mate. Applying the
tight-row estimate in both directions would make the unit deficit too large. -/
theorem Hyp.few (h : Hyp q A δ) (hx : Ordinary q A i x) :
    (missedPoints A x \ Y q A).card < k q - S q A - 1 := by
  by_contra hn
  have hs := h.small
  have hr := h.order
  have hk := h.gap
  have hu := h.upper
  have hl : 3 ≤ (missedPoints A x \ Y q A).card := by omega
  have hp := hx.card_missedPoints h.free h.bound
  have hsx : (missedPoints A x \ Y q A).card ≤ (missedPoints A x).card :=
    Finset.card_le_card Finset.sdiff_subset
  have hi : i ∈ X q A := mem_X.mpr (by omega)
  obtain ⟨j, hm⟩ := h.mate hx (by omega)
  have hj := h.mate_def hx (by omega) hm
  have hjp := mem_X.mp hj
  have hsum := h.two_def hi hj (h.mate_ne hx hm)
  have ht : u q A i = (k q : ℤ) - S q A - 2 := by omega
  have huj : u q A j = 1 := by omega
  -- The two points missed by y must include every ordinary point of i.
  obtain ⟨y, hyo⟩ := Finset.card_pos.mp ((Nat.zero_lt_succ 1).trans_le (h.ordinary_two hj))
  have hy := mem_ordinaryPoints.mp hyo
  have hpy := hy.card_missedPoints h.free h.bound
  have hsub : ordinaryPoints q A i ⊆ missedPoints A y \ Y q A := by
    intro z hz
    have hzo := mem_ordinaryPoints.mp hz
    refine Finset.mem_sdiff.mpr ⟨mem_missedPoints.mpr (NoJoin.symm (mem_missedPoints.mp ?_)), ?_⟩
    · by_contra hyz
      have hc := (h.cost (h.propagate hx hl hm hzo) hy.1 hy.2.1 hyz).trans
        (Finset.card_le_card Finset.sdiff_subset)
      have hkz := hzo.clean_other_lower h.free h.bound
      omega
    · exact fun h => (mem_Y.mp h).ne hzo.2.1.symm
  have hlo := h.ordinary_two hi
  have hhi := Finset.card_le_card (hsub.trans Finset.sdiff_subset)
  have hlow := h.ordinary_def hi
  have htight : (S q A : ℤ) ≤ u q A i + J q A i := by omega
  have hjb := h.mate_J_lower hx hm htight
  -- The reverse mate contains both ordinary points, so it must be i.
  obtain ⟨l, hyl⟩ := h.mate hy (hlo.trans (Finset.card_le_card hsub))
  have hil : i = l := by
    by_contra hne
    have hinc : ordinaryPoints q A i ⊆ row A i ∩ row A l :=
      Finset.subset_inter (fun _ hz => (mem_ordinaryPoints.mp hz).1) (hsub.trans (h.contains hy hyl))
    have := (Finset.card_le_card hinc).trans (h.free i l hne)
    omega
  subst l
  have hib := h.mate_J_lower hy hyl (by omega)
  have hd := h.drow i hi
  omega

end Grid.Small
