module

public import Grid.Small.Marker
public import Grid.Small.Pairs
public import Grid.Small.Repeat

/-! Direct 14 §4.1. Count marked lines in a pencil, then count ordered
pairs of lines at the marked points. -/

public section

namespace Grid.Small

variable {q δ : ℕ} {A : Board (n q)} {i p x : Fin (n q)}
  (h : Hyp q A δ) (ho : ∀ i, 2 ≤ (ordinaryPoints q A i).card)
  (hm : ∀ i x, Ordinary q A i x → (missedPoints A x \ Y q A).card ≤ 1)

include h ho hm

/-- At one ordinary point the clean lines have distinct mates. -/
private theorem pencil_mates (hx : Ordinary q A i x) :
    ((col A x).erase i ∩ cleanLines q A).card ≤
      (((col A x).erase i ∩ cleanLines q A).biUnion (avoidLines A)).card := by
  let L := (col A x).erase i ∩ cleanLines q A
  have hd : (L : Set _).PairwiseDisjoint (avoidLines A) := by
    intro l hl r hr hne
    apply Finset.disjoint_left.mpr
    intro j hjl hjr
    obtain ⟨hlx, hlc⟩ := Finset.mem_inter.mp hl
    obtain ⟨hrx, hrc⟩ := Finset.mem_inter.mp hr
    obtain ⟨z, hz, hzr⟩ := repeated_marker h ho hm
      (Finset.mem_inter.mpr ⟨avoidLines_symm hjl, hlc⟩)
      (Finset.mem_inter.mpr ⟨avoidLines_symm hjr, hrc⟩) hne
    have hxx : x ∈ row A l ∩ row A r := Finset.mem_inter.mpr
      ⟨mem_row.mpr (mem_col.mp (Finset.mem_erase.mp hlx).2),
       mem_row.mpr (mem_col.mp (Finset.mem_erase.mp hrx).2)⟩
    have hzx := Finset.card_le_one_iff.mp (h.free l r hne) hzr hxx
    have hdeg := marker_degree h ho hm hz
    have hsub : col A x ∩ X q A ⊆ {i} := by
      intro l hl
      obtain ⟨hlp, hX⟩ := Finset.mem_inter.mp hl
      exact Finset.mem_singleton.mpr (by
        by_contra hne
        exact hx.2.2 l hX hne (mem_row.mpr (mem_col.mp hlp)))
    rw [hzx, a] at hdeg
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  change L.card ≤ (L.biUnion (avoidLines A)).card
  rw [Finset.card_biUnion hd]
  calc
    _ = ∑ _l ∈ L, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l hl
      obtain ⟨hlf, hJ⟩ := mem_cleanLines.mp (Finset.mem_inter.mp hl).2
      exact Finset.card_pos.mpr (CleanMate h.free h.bound hlf hJ).1.exists

/-- Each marked point lies on many marked lines. Lines arising from two
different ordinary points are marked by their common clean-line intersection. -/
private theorem marked_pencil {M : Finset (Fin (n q))}
    (hM : ∀ j z, z ∈ commonMissed q A j \ Y q A → j ∈ M)
    (hi : p ∈ commonMissed q A i \ Y q A) :
    (if R q A + S q A + 1 = k q then R q A - 1 else R q A + 1) ≤
      (col A p ∩ M).card := by
  let L := fun x => ((col A x).erase i ∩ cleanLines q A).biUnion (avoidLines A)
  let d := ((S q A : ℤ) - u q A i - J q A i).toNat
  have hbudget : u q A i + J q A i ≤ (S q A : ℤ) := by
    by_cases hX : i ∈ X q A
    · exact h.drow i hX
    have hJ : J q A i ≤ S q A := Finset.card_le_card Finset.inter_subset_right
    rw [h.bound.u_eq_zero hX]
    omega
  have hd : d < S q A := by
    have := marker_dirty h ho hi
    unfold d
    omega
  have hlower : k q - R q A - S q A + d ≤ (ordinaryPoints q A i).card := by
    have h₁ := h.free.ordinary_lower h.bound i
    have h₂ : ((X q A).erase i).card ≤ R q A := Finset.card_le_card (Finset.erase_subset _ _)
    have h₃ := h.small
    have h₄ : u q A i = (k q : ℤ) - rowDeg A i := rfl
    unfold d
    omega
  have hp : colDeg A p = k q := v_eq_zero_iff.mp (h.bound.v_eq_zero (Finset.mem_sdiff.mp hi).2)
  have hmiss := mem_commonMissed.mp (Finset.mem_sdiff.mp hi).1
  apply repeated_lower L h.small hd (ho i) hlower hp
  · intro x hx j hj
    obtain ⟨l, hl, hjl⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hlx, hcl⟩ := Finset.mem_inter.mp hl
    obtain ⟨hlf, hJ⟩ := mem_cleanLines.mp hcl
    have hjp := (CleanMate h.free h.bound hlf hJ).2 j hjl x
      (mem_row.mpr (mem_col.mp (Finset.mem_erase.mp hlx).2)) p
      (mem_missedPoints.mp (hmiss x (mem_ordinaryPoints.mp hx))) hp
    exact mem_col.mpr (mem_row.mp hjp)
  · intro x hx
    have hx' := mem_ordinaryPoints.mp hx
    apply le_trans _ (pencil_mates h ho hm hx')
    have hclean := hx'.clean_other_lower h.free h.bound
    have hcount := hx'.card_missedPoints h.free h.bound
    have he := Finset.card_sdiff_add_card_inter (missedPoints A x) (Y q A)
    have hm' := hm i x hx'
    unfold d
    omega
  · intro x hx y hy hne j hj
    obtain ⟨hjx, hjy⟩ := Finset.mem_inter.mp hj
    obtain ⟨l, hl, hjl⟩ := Finset.mem_biUnion.mp hjx
    obtain ⟨r, hr, hjr⟩ := Finset.mem_biUnion.mp hjy
    obtain ⟨hlx, hlc⟩ := Finset.mem_inter.mp hl
    obtain ⟨hry, hrc⟩ := Finset.mem_inter.mp hr
    have hlr : l ≠ r := by
      rintro rfl
      exact (Finset.mem_erase.mp hlx).1 (h.free.row_eq hne
        (mem_col.mp (Finset.mem_erase.mp hlx).2) (mem_col.mp (Finset.mem_erase.mp hry).2)
        (mem_row.mp (mem_ordinaryPoints.mp hx).1) (mem_row.mp (mem_ordinaryPoints.mp hy).1))
    obtain ⟨z, hz, _⟩ := repeated_marker h ho hm
      (Finset.mem_inter.mpr ⟨avoidLines_symm hjl, hlc⟩)
      (Finset.mem_inter.mpr ⟨avoidLines_symm hjr, hrc⟩) hlr
    exact hM j z hz

/-- Direct 14 (9)–(10). Count the pairs of deficient lines and of marked
lines through each marked point. The two bounds exclude every mark. -/
theorem no_marks :
    (∀ i, commonMissed q A i ⊆ Y q A) ∧
    (∀ j, (avoidLines A j ∩ cleanLines q A).card ≤ 1) := by
  let C := fun i => commonMissed q A i \ Y q A
  let M := Finset.univ.filter fun i => (C i).Nonempty
  let P := M.biUnion C
  have hM : ∀ i p, p ∈ C i → i ∈ M :=
    fun i p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ i, p, hp⟩
  have hcard : M.card ≤ P.card := by
    have hd : (M : Set _).PairwiseDisjoint C := by
      intro i _ j _ hne
      exact Finset.disjoint_left.mpr fun _ hi hj => hne (marker_inj h ho hi hj)
    unfold P
    rw [Finset.card_biUnion hd]
    calc
      _ = ∑ _i ∈ M, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun _ hi => Finset.card_pos.mpr (Finset.mem_filter.mp hi).2
  have hs : ∀ i, commonMissed q A i ⊆ Y q A := by
    intro i p hp
    by_contra hn
    have hc : p ∈ C i := Finset.mem_sdiff.mpr ⟨hp, hn⟩
    have hpos : 0 < P.card := Finset.card_pos.mpr ⟨p, Finset.mem_biUnion.mpr ⟨i, hM i p hc, hc⟩⟩
    apply size_contradiction h.k_min h.order hpos
    · apply pair_bound_col (L := X q A) h.free
      intro p hp
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      exact marker_degree h ho hm hi
    · apply le_trans _ (Nat.mul_le_mul hcard (Nat.sub_le_sub_right hcard 1))
      apply pair_bound_col h.free
      intro p hp
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      exact marked_pencil h ho hm hM hi
  refine ⟨hs, fun j => Finset.card_le_one_iff.mpr ?_⟩
  intro l r hl hr
  by_contra hne
  obtain ⟨z, hz, _⟩ := repeated_marker h ho hm hl hr hne
  exact (Finset.mem_sdiff.mp hz).2 (hs j (Finset.mem_sdiff.mp hz).1)

end Grid.Small
