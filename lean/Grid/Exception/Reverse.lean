module

public import Grid.Exception.Pencil

/-! Reverse counting from the common deficient mate in direct 16 I §3.1. -/

public section

namespace Grid.Violation

variable {q δ : ℕ} {A : Board (n q)} {i N : Fin (n q)}

/-- An ordinary point y of N misses all ordinary points of i. Thus i is the
common mate at y, and every full point of i outside N must be missed by y. -/
theorem reverse_bound (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hdub : δ + 3 ≤ k q) (hi : i ∈ X q A) (hn : N ∈ X q A) (hne : i ≠ N)
    (ho : 2 ≤ (ordinaryPoints q A i).card)
    (hsize : R q A + 1 ≤ (fullRow q A N \ fullRow q A i).card)
    (hlower : (S q A : ℤ) ≤ u q A N + J q A N)
    (hm : ∀ x, Ordinary q A i x →
      missedPoints A x \ Y q A = fullRow q A N \ fullRow q A i) :
    ((fullRow q A i \ fullRow q A N).card : ℤ) ≤ 1 + u q A N := by
  have hpos : 0 < (ordinaryPoints q A N).card := by
    have hcount := hf.ordinary_lower hb N
    rw [Finset.card_erase_of_mem hn] at hcount
    have hrow : (fullRow q A N).card + J q A N = rowDeg A N :=
      Finset.card_sdiff_add_card_inter _ _
    have hsub : R q A + 1 ≤ (fullRow q A N).card :=
      hsize.trans (Finset.card_le_card Finset.sdiff_subset)
    unfold R at hsub
    omega
  obtain ⟨y, hy'⟩ := Finset.card_pos.mp hpos
  have hy := mem_ordinaryPoints.mp hy'
  have hyN : y ∈ fullRow q A N \ fullRow q A i := by
    have hfull : y ∉ Y q A := fun h => (mem_Y.mp h).ne hy.2.1.symm
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hy.1, hfull⟩,
      fun h => hy.2.2 i hi hne (Finset.mem_sdiff.mp h).1⟩
  have hmiss : ordinaryPoints q A i ⊆ missedPoints A y \ Y q A := by
    intro x hx
    have hox := mem_ordinaryPoints.mp hx
    have hym : y ∈ missedPoints A x \ Y q A := by rwa [hm x hox]
    exact Finset.mem_sdiff.mpr ⟨mem_missedPoints.mpr
      (mem_missedPoints.mp (Finset.mem_sdiff.mp hym).1).symm,
      fun h => (mem_Y.mp h).ne hox.2.1.symm⟩
  have hK : (k q : ℤ) - u q A N - 1 ≤ K q A y := by
    have hcount := hy.clean_other_lower hf hb
    have hle : ((col A y).erase N ∩ cleanLines q A).card ≤ K q A y :=
      Finset.card_le_card (Finset.inter_subset_inter (Finset.erase_subset _ _) (Finset.Subset.refl _))
    omega
  have hKpos : 0 < K q A y := by
    have := hd.u_add_R_le hb N
    omega
  obtain ⟨j, _, ha, hsub⟩ := mate hf hb hKpos (ho.trans (Finset.card_le_card hmiss))
  have heq : j = i := by
    by_contra hji
    have hrow : ordinaryPoints q A i ⊆ row A i := Finset.filter_subset _ _
    have hle := Finset.card_le_card (Finset.subset_inter (hmiss.trans hsub) hrow)
    have := hf j i hji
    omega
  subst j
  rw [← hy.card_missedPoints hf hb]
  apply Int.ofNat_le.mpr
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hwi, hwn⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hrow, hfull⟩ := Finset.mem_sdiff.mp hwi
  have he : (N,w) ∉ A := fun h => hwn (Finset.mem_sdiff.mpr ⟨mem_row.mpr h, hfull⟩)
  apply mem_missedPoints.mpr
  by_contra hjoin
  have := K_le hf ha hrow (hb.v_eq_zero hfull) hjoin
  have := hd.F_add_u_le hb he
  omega

end Grid.Violation
