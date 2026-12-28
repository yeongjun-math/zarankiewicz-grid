module

public import Grid.Local.CleanMate

/-! Pencils through ordinary points and the cost of the other deficient lines. -/

@[expose] public section

namespace Grid

/-- Lines through x that must also hit a set not containing x use distinct hits. -/
theorem Free.pencil_le {I C : Type} [DecidableEq I] [DecidableEq C] [Fintype I] [Fintype C]
    {A : Inc I C} (hf : Free A) {L : Finset I} {P : Finset C} {x : C}
    (hL : L ⊆ col A x) (hx : x ∉ P) (hit : ∀ j ∈ L, ∃ p ∈ P, p ∈ row A j) :
    L.card ≤ P.card := by
  have hs : L ⊆ P.biUnion (fun p => col A x ∩ col A p) := by
    intro j hj
    obtain ⟨p, hp, hjp⟩ := hit j hj
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_inter.mpr
      ⟨hL hj, mem_col.mpr (mem_row.mp hjp)⟩⟩
  have h := Finset.card_biUnion_le_card_mul P (fun p => col A x ∩ col A p) 1
    (fun p hp => free_iff_cols.mp hf x p (fun he => hx (he.symm ▸ hp)))
  rw [mul_one] at h
  exact (Finset.card_le_card hs).trans h

variable {q δ : ℕ} {A : Board (n q)} {i x : Fin (n q)}

def ordinaryPoints (q : ℕ) (A : Board (n q)) (i : Fin (n q)) : Finset (Fin (n q)) :=
  (row A i).filter fun x => v q A x = 0 ∧ ∀ j ∈ X q A, j ≠ i → x ∉ row A j

@[simp] theorem mem_ordinaryPoints : x ∈ ordinaryPoints q A i ↔ Ordinary q A i x :=
  Finset.mem_filter

/-- On the dual board a line through x is ordinary if it is full and
contains no deficient point other than possibly x. -/
theorem ordinary_transpose_iff : Ordinary q (transpose A) x i ↔
    i ∈ col A x ∧ u q A i = 0 ∧ ∀ p ∈ Y q A, p ≠ x → i ∉ col A p := by
  simp only [Ordinary, row_transpose, v_transpose, X_transpose]

theorem Ordinary.F_eq (hx : Ordinary q A i x) (hb : Bounded (k q) A) :
    F q A x = u q A i := by
  apply Finset.sum_eq_single_of_mem i (mem_col.mpr (mem_row.mp hx.1))
  intro j hj hji
  exact hb.u_eq_zero fun h => hx.2.2 j h hji (mem_row.mpr (mem_col.mp hj))

theorem Ordinary.card_missedPoints (hx : Ordinary q A i x) (hf : Free A)
    (hb : Bounded (k q) A) : ((missedPoints A x).card : ℤ) = 1 + u q A i := by
  rw [Noncollinear hf (v_eq_zero_iff.mp hx.2.1), hx.F_eq hb]

theorem Ordinary.card_avoidLines (hi : Ordinary q (transpose A) x i) (hf : Free A)
    (hb : Bounded (k q) A) : ((avoidLines A i).card : ℤ) = 1 + v q A x := by
  simpa only [missedPoints_transpose, u_transpose] using
    hi.card_missedPoints hf.transpose (bounded_transpose_iff.mpr hb)

/-- Direct 14 (1). Erasing i accounts for its indicator even when i is full. -/
theorem Free.ordinary_lower (hf : Free A) (hb : Bounded (k q) A) (i) :
    rowDeg A i + (avoidLines A i ∩ X q A).card ≤
      (ordinaryPoints q A i).card + J q A i + ((X q A).erase i).card := by
  let L := (row A i \ Y q A) \ ordinaryPoints q A i
  let W := avoidLines A i ∩ X q A
  let D := (X q A).erase i
  have hw : W ⊆ D := by
    intro j hj
    obtain ⟨ha, hX⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_erase.mpr ⟨(mem_avoidLines.mp ha).1.symm, hX⟩
  have hl : L ⊆ col (Grid.transpose A) i := by
    rw [col_transpose]
    exact Finset.sdiff_subset.trans Finset.sdiff_subset
  have hcount : L.card ≤ (D \ W).card := by
    apply hf.transpose.pencil_le hl (fun hi =>
      Finset.notMem_erase _ _ (Finset.mem_sdiff.mp hi).1)
    intro x hx
    obtain ⟨hxy, ho⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hi, hy⟩ := Finset.mem_sdiff.mp hxy
    by_contra hn
    refine ho (mem_ordinaryPoints.mpr ⟨hi, hb.v_eq_zero hy, ?_⟩)
    intro j hj hji hxj
    have hnj : j ∉ W := fun h =>
      Finset.disjoint_left.mp (mem_avoidLines.mp (Finset.mem_inter.mp h).1).2 hi hxj
    exact hn ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hji, hj⟩, hnj⟩,
      by rw [row_transpose]; exact mem_col.mpr (mem_row.mp hxj)⟩
  have hc := Finset.card_sdiff_add_card_eq_card hw
  have hu := Finset.card_le_card_sdiff_add_card (s := row A i \ Y q A)
    (t := ordinaryPoints q A i)
  have hy := Finset.card_sdiff_add_card_inter (row A i) (Y q A)
  change (row A i).card + W.card ≤ (ordinaryPoints q A i).card + (row A i ∩ Y q A).card + D.card
  unfold L at hcount
  omega

theorem Free.ordinary_lower_dual (hf : Free A) (hb : Bounded (k q) A) (p) :
    colDeg A p + (missedPoints A p ∩ Y q A).card ≤
      (ordinaryPoints q (Grid.transpose A) p).card + a q A p + ((Y q A).erase p).card := by
  simpa only [rowDeg_transpose, avoidLines_transpose, X_transpose, J_transpose] using
    hf.transpose.ordinary_lower (bounded_transpose_iff.mpr hb) p

/-- Each other line meeting i contributes its deficit to at most one summand.
The deficient avoiding lines still cost one unit apiece. -/
theorem Free.sum_F_sub_le (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    {s : Finset (Fin (n q))} (hs : s ⊆ row A i) :
    (∑ x ∈ s, (F q A x - u q A i)) + u q A i + ((avoidLines A i ∩ X q A).card : ℤ) ≤ δ := by
  let parts := fun x => (col A x).erase i
  have hp : (s : Set _).PairwiseDisjoint parts := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro j hj hk
    obtain ⟨hji, hjx⟩ := Finset.mem_erase.mp hj
    exact hji (hf.row_eq hxy (mem_col.mp hjx) (mem_col.mp (Finset.mem_erase.mp hk).2)
      (mem_row.mp (hs hx)) (mem_row.mp (hs hy)))
  have hn : i ∉ s.biUnion parts := by
    intro hi
    obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hi
    exact Finset.notMem_erase _ _ h
  have hu : ∑ j ∈ s.biUnion parts, u q A j = ∑ x ∈ s, (F q A x - u q A i) := by
    rw [Finset.sum_biUnion hp]
    apply Finset.sum_congr rfl
    intro x hx
    exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (mem_col.mpr (mem_row.mp (hs hx))))
  have hw : avoidLines A i ∩ X q A ⊆ X q A \ insert i (s.biUnion parts) := by
    intro j hj
    obtain ⟨ha, hX⟩ := Finset.mem_inter.mp hj
    obtain ⟨hne, hdj⟩ := mem_avoidLines.mp ha
    refine Finset.mem_sdiff.mpr ⟨hX, fun h => ?_⟩
    obtain ⟨x, hx, hxj⟩ := Finset.mem_biUnion.mp ((Finset.mem_insert.mp h).resolve_left hne.symm)
    exact Finset.disjoint_left.mp hdj (hs hx) (mem_row.mpr (mem_col.mp (Finset.mem_erase.mp hxj).2))
  have h := hd.sum_u_add_outside hb (insert i (s.biUnion parts))
  rw [Finset.sum_insert hn, hu] at h
  have := Finset.card_le_card hw
  omega

theorem Free.sum_E_sub_le (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    {s : Finset (Fin (n q))} (hs : s ⊆ col A x) :
    (∑ i ∈ s, (E q A i - v q A x)) + v q A x + ((missedPoints A x ∩ Y q A).card : ℤ) ≤ δ := by
  simpa only [F_transpose, u_transpose, avoidLines_transpose, X_transpose] using
    hf.transpose.sum_F_sub_le (bounded_transpose_iff.mpr hb) (defect_transpose_iff.mpr hd)
      (i := x) (s := s) (by rwa [row_transpose])

/-- A nonclean full line through x other than i uses a deficient point outside
both i and Pₓ. Two different lines in this pencil cannot use the same point. -/
theorem Free.clean_in_pencil (hf : Free A) (hx : x ∈ row A i) (hv : v q A x = 0)
    {L : Finset (Fin (n q))} (hl : L ⊆ (col A x).erase i)
    (hfull : ∀ j ∈ L, rowDeg A j = k q) :
    L.card + J q A i + (missedPoints A x ∩ Y q A).card ≤
      (L ∩ cleanLines q A).card + S q A := by
  let D := Y q A \ row A i
  have he : D ∩ missedPoints A x = missedPoints A x ∩ Y q A := by
    ext p
    rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h =>
      ⟨⟨h.2, fun hi => Finset.disjoint_left.mp (disjoint_missedPoints hx) hi h.1⟩, h.1⟩⟩
  have hbad : (L \ cleanLines q A).card ≤ (D \ missedPoints A x).card := by
    apply hf.pencil_le (Finset.sdiff_subset.trans (hl.trans (Finset.erase_subset _ _)))
      (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hx)
    intro j hj
    obtain ⟨hjL, hn⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hji, hjx⟩ := Finset.mem_erase.mp (hl hjL)
    have hJ : J q A j ≠ 0 := fun hz => hn (mem_cleanLines.mpr ⟨hfull j hjL, hz⟩)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hJ)
    obtain ⟨hjp, hy⟩ := Finset.mem_inter.mp hp
    have hpne : p ≠ x := by
      rintro rfl
      exact (mem_Y.mp hy).ne hv.symm
    have hnp : p ∉ row A i := fun hip =>
      hpne (hf.col_eq hji (mem_row.mp hjp) (mem_row.mp hip) (mem_col.mp hjx) (mem_row.mp hx))
    have hnm : p ∉ missedPoints A x := fun h =>
      (mem_missedPoints.mp h).2 j (mem_col.mp hjx) (mem_row.mp hjp)
    exact ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hnp⟩, hnm⟩, hjp⟩
  have h1 := Finset.card_sdiff_add_card_inter (Y q A) (row A i)
  rw [Finset.inter_comm] at h1
  have h2 := Finset.card_sdiff_add_card_inter D (missedPoints A x)
  rw [he] at h2
  have h3 := Finset.card_sdiff_add_card_inter L (cleanLines q A)
  unfold S J
  unfold D at hbad h2
  omega

/-- Direct 16 I (1). The point is full, but may lie on several deficient lines. -/
theorem Free.clean_through_lower (hf : Free A) (hb : Bounded (k q) A) (hi : i ∈ X q A)
    (hx : x ∈ row A i) (hv : v q A x = 0) :
    k q + J q A i + (missedPoints A x ∩ Y q A).card ≤
      (col A x ∩ cleanLines q A).card + a q A x + S q A := by
  have hl : col A x \ X q A ⊆ (col A x).erase i := by
    intro j hj
    obtain ⟨hjx, hn⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_erase.mpr ⟨fun he => hn (he.symm ▸ hi), hjx⟩
  have h := hf.clean_in_pencil hx hv hl
    (fun _ hj => u_eq_zero_iff.mp (hb.u_eq_zero (Finset.mem_sdiff.mp hj).2))
  have hc := Finset.card_sdiff_add_card_inter (col A x) (X q A)
  have he : (col A x).card = k q := v_eq_zero_iff.mp hv
  have hle : ((col A x \ X q A) ∩ cleanLines q A).card ≤ (col A x ∩ cleanLines q A).card :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset (Finset.Subset.refl _))
  unfold a
  omega

/-- Direct 14 (3) and 15 (17). Count only lines other than i. -/
theorem Ordinary.clean_other_lower (hx : Ordinary q A i x) (hf : Free A)
    (hb : Bounded (k q) A) :
    k q - 1 + J q A i + (missedPoints A x ∩ Y q A).card ≤
      ((col A x).erase i ∩ cleanLines q A).card + S q A := by
  have hfull : ∀ j ∈ (col A x).erase i, rowDeg A j = k q := by
    intro j hj
    obtain ⟨hne, hjx⟩ := Finset.mem_erase.mp hj
    exact u_eq_zero_iff.mp (hb.u_eq_zero fun h =>
      hx.2.2 j h hne (mem_row.mpr (mem_col.mp hjx)))
  have h := hf.clean_in_pencil hx.1 hx.2.1 (Finset.Subset.refl _) hfull
  have he : (col A x).card = k q := v_eq_zero_iff.mp hx.2.1
  rwa [Finset.card_erase_of_mem (mem_col.mpr (mem_row.mp hx.1)), he] at h

end Grid
