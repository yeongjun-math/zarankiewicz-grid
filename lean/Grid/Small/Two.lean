module

public import Grid.Small.Basic

/-! Direct 14 §3.3. When x misses just the two ordinary points of its mate j,
each of those points must miss a second full point. -/

public section

namespace Grid.Small

variable {q δ : ℕ} {A : Board (n q)} {i j x y M : Fin (n q)}

/-- If x is the only full point missed by y, a line M through x other than i
can be the mate of at most one clean line in the pencil through y. An ordinary
point w on M differs from x and misses only one point. -/
private theorem pencil_one (h : Hyp q A δ)
    (ho : ∀ i, 2 ≤ (ordinaryPoints q A i).card)
    (hx : Ordinary q A i x) (hi : i ∈ X q A)
    (hyx : x ∈ missedPoints A y \ Y q A)
    (honly : (missedPoints A y \ Y q A).card ≤ 1)
    (hM : M ∈ (col A x).erase i) :
    ((col A y).erase j ∩ cleanLines q A ∩ avoidLines A M).card ≤ 1 := by
  obtain ⟨hMi, hMx⟩ := Finset.mem_erase.mp hM
  have hfull : u q A M = 0 := h.bound.u_eq_zero fun hM' =>
    hx.2.2 M hM' hMi (mem_row.mpr (mem_col.mp hMx))
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (ordinaryPoints q A M).card by
    have := ho M
    omega)
  have hw' := mem_ordinaryPoints.mp hw
  have hn : y ∉ missedPoints A w := by
    intro hm
    have hwmiss : w ∈ missedPoints A y \ Y q A := Finset.mem_sdiff.mpr
      ⟨mem_missedPoints.mpr (mem_missedPoints.mp hm).symm,
        fun hy => (mem_Y.mp hy).ne hw'.2.1.symm⟩
    exact hw'.2.2 i hi hMi.symm ((Finset.card_le_one_iff.mp honly hyx hwmiss) ▸ hx.1)
  apply le_trans _ (show (missedPoints A w).card ≤ 1 by
    have := hw'.card_missedPoints h.free h.bound
    omega)
  apply h.free.pencil_le (Finset.inter_subset_left.trans
    (Finset.inter_subset_left.trans (Finset.erase_subset _ _))) hn
  intro l hl
  obtain ⟨hl', ha⟩ := Finset.mem_inter.mp hl
  have hc := mem_cleanLines.mp (Finset.mem_inter.mp hl').2
  exact hw'.hit h.free (mem_fullAvoidLines.mpr ⟨ha, hc.1⟩)

/-- The mates through x consist of i and nonclean lines. Clean lines through
x other than i already have j as their unique mate. -/
private theorem pencil_split (h : Hyp q A δ)
    (hx : Ordinary q A i x) (hyx : x ∈ missedPoints A y \ Y q A)
    (hm : (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j) :
    let L := (col A y).erase j ∩ cleanLines q A
    let D := (col A x).erase i \ cleanLines q A
    L ⊆ (col A y ∩ avoidLines A i) ∪ D.biUnion (fun M => L ∩ avoidLines A M) := by
  intro L D l hl
  obtain ⟨hly, hc⟩ := Finset.mem_inter.mp hl
  obtain ⟨hlj, hly⟩ := Finset.mem_erase.mp hly
  obtain ⟨hr, hJ⟩ := mem_cleanLines.mp hc
  obtain ⟨hu, hmate⟩ := CleanMate h.free h.bound hr hJ
  obtain ⟨M, ha⟩ := hu.exists
  have hMx := hmate M ha y (mem_row.mpr (mem_col.mp hly)) x
    (mem_missedPoints.mp (Finset.mem_sdiff.mp hyx).1) (v_eq_zero_iff.mp hx.2.1)
  by_cases he : M = i
  · subst M
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hly, avoidLines_symm ha⟩)
  have hx' := Finset.mem_erase.mpr ⟨he, mem_col.mpr (mem_row.mp hMx)⟩
  have hn : M ∉ cleanLines q A := by
    intro hM
    obtain ⟨hd, hJ'⟩ := mem_cleanLines.mp hM
    exact hlj ((CleanMate h.free h.bound hd hJ').1.unique (avoidLines_symm ha)
      (avoidLines_symm (hm (Finset.mem_inter.mpr ⟨hx', hM⟩))))
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨M, Finset.mem_sdiff.mpr ⟨hx', hn⟩, Finset.mem_inter.mpr ⟨hl, avoidLines_symm ha⟩⟩)

/-- The exceptional mate i costs at most t + Jᵢ + 1 lines in the pencil. -/
private theorem pencil_exception (h : Hyp q A δ)
    (hy : Ordinary q A j y) (hne : i ≠ j) (hi : i ∈ X q A)
    (honly : (missedPoints A y \ Y q A).card ≤ 1) :
    ((col A y ∩ avoidLines A i).card : ℤ) ≤ u q A i + J q A i + 1 := by
  have hblank : (i,y) ∉ A := fun hyi => hy.2.2 i hi hne (mem_row.mpr hyi)
  have ha := h.free.avoid_through (q := q) hblank
  have h1 : ((row A i ∩ missedPoints A y) \ Y q A).card ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) honly
    intro z hz
    obtain ⟨hz', hn⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz').2, hn⟩
  have h2 : (row A i ∩ missedPoints A y ∩ Y q A).card ≤ J q A i :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_left (Finset.Subset.refl _))
  have := Finset.card_sdiff_add_card_inter (row A i ∩ missedPoints A y) (Y q A)
  rw [hy.2.1] at ha
  omega

/-- If the full points missed by x are exactly the two ordinary points on j,
neither can miss only x among full points. -/
theorem Hyp.two_misses (h : Hyp q A δ)
    (ho : ∀ i, 2 ≤ (ordinaryPoints q A i).card)
    (hx : Ordinary q A i x) (hl : (missedPoints A x \ Y q A).card = 2)
    (hm : (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j)
    (hi : i ∈ X q A) (hj : j ∈ X q A)
    (heq : missedPoints A x \ Y q A = ordinaryPoints q A j)
    (hy : Ordinary q A j y) : 2 ≤ (missedPoints A y \ Y q A).card := by
  by_contra hn
  have honly : (missedPoints A y \ Y q A).card ≤ 1 := by omega
  have hxy : y ∈ missedPoints A x \ Y q A := heq.symm ▸ mem_ordinaryPoints.mpr hy
  have hnj := mem_missedPoints.mp (Finset.mem_sdiff.mp hxy).1
  have hyx : x ∈ missedPoints A y \ Y q A := Finset.mem_sdiff.mpr
    ⟨mem_missedPoints.mpr hnj.symm, fun hY => (mem_Y.mp hY).ne hx.2.1.symm⟩
  have hne : i ≠ j := fun he => hnj.2 i (mem_row.mp hx.1) (he.symm ▸ mem_row.mp hy.1)
  let L := (col A y).erase j ∩ cleanLines q A
  let D := (col A x).erase i \ cleanLines q A
  have hcost : L.card ≤ (col A y ∩ avoidLines A i).card + D.card := by
    apply (Finset.card_le_card (pencil_split h hx hyx hm)).trans
    apply le_trans (Finset.card_union_le _ _)
    apply Nat.add_le_add le_rfl
    have hcount := Finset.card_biUnion_le_card_mul D (fun M => L ∩ avoidLines A M) 1
      (fun _ hM => pencil_one h ho hx hi hyx honly (Finset.mem_sdiff.mp hM).1)
    rwa [mul_one] at hcount
  have hD : (D.card : ℤ) ≤ (S q A : ℤ) - J q A i - u q A i + 1 := by
    have hk := hx.clean_other_lower h.free h.bound
    have := hx.card_missedPoints h.free h.bound
    have := Finset.card_sdiff_add_card_inter (missedPoints A x) (Y q A)
    have hcnt := Finset.card_sdiff_add_card_inter ((col A x).erase i) (cleanLines q A)
    have hcol : (col A x).card = k q := v_eq_zero_iff.mp hx.2.1
    rw [Finset.card_erase_of_mem (mem_col.mpr (mem_row.mp hx.1)), hcol] at hcnt
    unfold D
    omega
  have hL : k q - 1 ≤ L.card := by
    have hjcard : (ordinaryPoints q A j).card = 2 := heq ▸ hl
    have := h.ordinary_def hj
    have := h.small
    have := hy.clean_other_lower h.free h.bound
    have := hy.card_missedPoints h.free h.bound
    have := Finset.card_sdiff_add_card_inter (missedPoints A y) (Y q A)
    unfold L
    omega
  have := pencil_exception h hy hne hi honly
  have := h.gap
  omega

end Grid.Small
