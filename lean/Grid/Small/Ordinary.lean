module

public import Grid.Small.Basic

/-! Direct 14 §3.3. Two ordinary points are needed even on full lines. -/

public section

namespace Grid.Small

variable {q δ : ℕ} {A : Board (n q)} {i j : Fin (n q)}

/-- When the nonordinary full points of a full line exhaust the budget
of deficient lines, each deficient line has its own ordinary point there. -/
private theorem tight_hit (hf : Free A) (hb : Bounded (k q) A) (hi : i ∉ X q A)
    (hc : R q A ≤ ((row A i \ Y q A) \ ordinaryPoints q A i).card)
    (hj : j ∈ X q A) : ∃ x ∈ row A i, Ordinary q A j x := by
  by_contra hn
  let T := (row A i \ Y q A) \ ordinaryPoints q A i
  have hT : T ⊆ col (transpose A) i := by
    rw [col_transpose]
    exact Finset.sdiff_subset.trans Finset.sdiff_subset
  refine (Finset.card_erase_lt_of_mem hj).not_ge (hc.trans ?_)
  apply hf.transpose.pencil_le hT (fun h => hi (Finset.mem_erase.mp h).2)
  intro x hx
  obtain ⟨hxy, ho⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hxi, hy⟩ := Finset.mem_sdiff.mp hxy
  have hv := hb.v_eq_zero hy
  by_contra hd
  have hother : ∀ l ∈ X q A, l ≠ j → x ∉ row A l := by
    intro l hl hne hxl
    exact hd ⟨l, Finset.mem_erase.mpr ⟨hne, hl⟩,
      by rw [row_transpose]; exact mem_col.mpr (mem_row.mp hxl)⟩
  refine ho (mem_ordinaryPoints.mpr ⟨hxi, hv, ?_⟩)
  intro l hl _ hxl
  by_cases he : l = j
  · subst l
    exact hn ⟨x, hxi, hxl, hv, hother⟩
  exact hother l hl he hxl

private theorem exists_unit (hd : Defect q A δ) (hb : Bounded (k q) A)
    (hlt : δ < 2 * R q A) : ∃ j ∈ X q A, u q A j = 1 := by
  by_contra hn
  have hsum : (∑ _ ∈ X q A, (2 : ℤ)) ≤ ∑ j ∈ X q A, u q A j := by
    apply Finset.sum_le_sum
    intro j hj
    have hpos := mem_X.mp hj
    have hne : u q A j ≠ 1 := fun he => hn ⟨j, hj, he⟩
    omega
  rw [Finset.sum_const, nsmul_eq_mul, hd.sum_X hb] at hsum
  unfold R at hlt
  omega

/-- A full line with at most one ordinary point contains all deficient points.
Its intersection with a unit deficient line would miss two full points.
The resulting deficient mate must have an ordinary point on the full line,
where it cannot be missed by the intersection point. -/
theorem Hyp.all_two (h : Hyp q A δ)
    (hN : ∀ i x, Ordinary q A i x → 2 ≤ (missedPoints A x \ Y q A).card →
      ∃ j ∈ X q A, ordinaryPoints q A j ⊆ missedPoints A x)
    (i) : 2 ≤ (ordinaryPoints q A i).card := by
  by_cases hi : i ∈ X q A
  · exact h.ordinary_two hi
  by_contra hsmall
  have hfull := u_eq_zero_iff.mp (h.bound.u_eq_zero hi)
  have hlo := h.free.ordinary_lower h.bound i
  rw [Finset.erase_eq_of_notMem hi, hfull] at hlo
  change k q + _ ≤ _ + R q A at hlo
  have hsm := h.small
  have hjs : J q A i ≤ S q A := Finset.card_le_card Finset.inter_subset_right
  have hY : Y q A ⊆ row A i := by
    have he : row A i ∩ Y q A = Y q A :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (show S q A ≤ J q A i by omega)
    exact he ▸ Finset.inter_subset_left
  have hc : R q A ≤ ((row A i \ Y q A) \ ordinaryPoints q A i).card := by
    have hcard := Finset.card_sdiff_add_card_inter (row A i) (Y q A)
    change (row A i \ Y q A).card + J q A i = rowDeg A i at hcard
    have hbound := Finset.card_le_card_sdiff_add_card
      (s := row A i \ Y q A) (t := ordinaryPoints q A i)
    omega
  have hup := h.upper
  have hor := h.order
  obtain ⟨j, hj, hu⟩ := exists_unit h.defect h.bound (by omega)
  obtain ⟨x, hxi, hx⟩ := tight_hit h.free h.bound hi hc hj
  have hcard := hx.card_missedPoints h.free h.bound
  have hm : 2 ≤ (missedPoints A x \ Y q A).card := by
    rw [Finset.sdiff_eq_self_of_disjoint ((disjoint_missedPoints hxi).symm.mono_right hY)]
    omega
  obtain ⟨l, hl, hsub⟩ := hN j x hx hm
  obtain ⟨z, hzi, hz⟩ := tight_hit h.free h.bound hi hc hl
  exact Finset.disjoint_left.mp (disjoint_missedPoints hxi) hzi (hsub (mem_ordinaryPoints.mpr hz))

end Grid.Small
