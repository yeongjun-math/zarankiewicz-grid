module

public import Grid.Large.Compare

/-! Direct 15 (23). Count a full mate that meets the unit line once for each
partner it contains. A disjoint full mate costs one use of the unique line
through both partners. -/

public section
namespace Grid.LargeProof

variable {q δ : ℕ} {A : Board (n q)} {i x p b M : Fin (n q)}

private theorem pair_hit_le :
    (row A M ∩ {p,b}).card ≤
      (if M ∈ col A p then 1 else 0) + (if M ∈ col A b then 1 else 0) := by
  have single (z : Fin (n q)) : (row A M ∩ {z}).card = if M ∈ col A z then 1 else 0 := by
    split
    next h =>
      rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr
        (mem_row.mpr (mem_col.mp h))), Finset.card_singleton]
    next h =>
      have dis : Disjoint (row A M) {z} := by simpa using h
      rw [Finset.disjoint_iff_inter_eq_empty.mp dis, Finset.card_empty]
  rw [← single, ← single]
  have hp : ({p,b} : Finset (Fin (n q))) = {p} ∪ {b} := by simp
  rw [hp, Finset.inter_union_distrib_left]
  exact Finset.card_union_le _ _

private theorem full_usage_bound
    (s : Setup q A δ) (hx : Ordinary q A i x)
    (hpair : missedPoints A x = {p,b}) (hne : M ≠ i) (hm : M ∉ X q A) :
    usage q A i x M ≤ (if M ∈ fullLinks q A i p then 1 else 0) +
      (if M ∈ fullLinks q A i b then 1 else 0) +
      (if M ∈ col A p ∩ col A b then 1 else 0) := by
  by_cases he : (M,x) ∈ A
  · have dis : Disjoint (pencil q A i x) (avoidLines A M) := by
      apply Finset.disjoint_left.mpr
      intro L hL ha
      have hLx := (Finset.mem_erase.mp (Finset.mem_inter.mp hL).1).2
      exact Finset.disjoint_left.mp (mem_avoidLines.mp ha).2 (mem_row.mpr he)
        (mem_row.mpr (mem_col.mp hLx))
    simp [usage, Finset.disjoint_iff_inter_eq_empty.mp dis]
  have hu : usage q A i x M ≤ ((col A x).erase i ∩ avoidLines A M).card :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_left (Finset.Subset.refl _))
  have hl := lambda_count s.hf hx he
  rw [s.hb.u_eq_zero hm, hpair, Finset.inter_union_distrib_left] at hl
  have hc := Finset.card_union_le (row A M ∩ row A i) (row A M ∩ {p,b})
  have hp := pair_hit_le (A := A) (M := M) (p := p) (b := b)
  by_cases ha : M ∈ avoidLines A i
  · have hd : (row A M ∩ row A i).card = 0 := by
      rw [Finset.disjoint_iff_inter_eq_empty.mp (mem_avoidLines.mp ha).2.symm, Finset.card_empty]
    by_cases hpM : M ∈ col A p <;> by_cases hbM : M ∈ col A b <;>
      simp only [Finset.mem_inter, hpM, hbM, and_self, false_and, and_false, ite_true,
        ite_false] at hp ⊢ <;> omega
  · have hmi := s.hf M i hne
    simp only [fullLinks, links, Finset.mem_sdiff, ha, hm, not_false_eq_true, and_true]
    omega

private theorem indicator_sum_le (L T : Finset (Fin (n q))) :
    (∑ M ∈ L, if M ∈ T then 1 else 0) ≤ T.card := by
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  exact Finset.card_le_card Finset.inter_subset_right

/-- Lower bound (23) for the combined number of full connecting lines.
A line joining both partners to i is counted in both summands. -/
theorem links_lower
    (s : Setup q A δ) (h : BothDef q A) (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hne : p ≠ b) (hpair : missedPoints A x = {p,b}) :
    J q A i + 3 ≤ (fullLinks q A i p).card + (fullLinks q A i b).card := by
  let L := Finset.univ.erase i
  have hupper : (pencil q A i x).card ≤
      ∑ M ∈ L, ((if M ∈ X q A \ units q A then 1 else 0) +
        (if M ∈ fullLinks q A i p then 1 else 0) +
        (if M ∈ fullLinks q A i b then 1 else 0) +
        (if M ∈ col A p ∩ col A b then 1 else 0)) := by
    refine (pencil_cover s hx).trans (Finset.sum_le_sum ?_)
    intro M hM
    have hmi := (Finset.mem_erase.mp hM).1
    by_cases hm : M ∈ X q A
    · obtain ⟨z, hz⟩ := s.ho hm
      have hu := usage_le s hi hx hm hz
      by_cases hm1 : u q A M = 1
      · rw [Finset.sdiff_eq_empty_iff_subset.mpr (h hm1 hz), Finset.card_empty] at hu
        exact hu.trans (Nat.zero_le _)
      · have hmem := Finset.mem_sdiff.mpr ⟨hm, mt mem_units.mp hm1⟩
        rw [ite_eq_left hmem]
        have := s.hone hm hz
        omega
    · have := full_usage_bound s hx hpair hmi hm
      omega
  simp only [Finset.sum_add_distrib] at hupper
  have hnon := indicator_sum_le L (X q A \ units q A)
  have hp := indicator_sum_le L (fullLinks q A i p)
  have hb := indicator_sum_le L (fullLinks q A i b)
  have hc := (indicator_sum_le L (col A p ∩ col A b)).trans (free_iff_cols.mp s.hf p b hne)
  have hlow := hx.clean_other_lower s.hf s.hb
  rw [Finset.inter_eq_left.mpr (h hi hx), hpair, Finset.card_pair hne] at hlow
  unfold pencil at hupper
  have := nonunit_le s
  have := s.hδ
  have := s.hr
  omega

end Grid.LargeProof
