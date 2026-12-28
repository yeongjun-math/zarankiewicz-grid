module

public import Grid.Large.Setup

/-! Counting avoiding lines in a pencil and charging clean lines to their unique mates. -/

public section
namespace Grid.LargeProof

variable {q δ : ℕ} {A : Board (n q)} {i x M : Fin (n q)}

/-- Direct 15 (18). The excluded line i either avoids M or meets it once. -/
theorem lambda_count (hf : Free A) (hx : Ordinary q A i x) (he : (M,x) ∉ A) :
    ((((col A x).erase i ∩ avoidLines A M).card) : ℤ) =
      u q A M - 1 + ((row A M ∩ (row A i ∪ missedPoints A x)).card : ℤ) := by
  have h := hf.avoid_through (q := q) he
  rw [hx.2.1] at h
  have hne : M ≠ i := fun eq => he (eq.symm ▸ mem_row.mp hx.1)
  have hdis := (disjoint_missedPoints hx.1).mono (Finset.inter_subset_right (s₁ := row A M))
    (Finset.inter_subset_right (s₁ := row A M))
  rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdis]
  have her : (col A x).erase i ∩ avoidLines A M = (col A x ∩ avoidLines A M).erase i := by
    ext
    simp only [Finset.mem_inter, Finset.mem_erase, and_assoc]
  rw [her]
  by_cases hi : i ∈ avoidLines A M
  · rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hx.1), hi⟩),
      Finset.disjoint_iff_inter_eq_empty.mp (mem_avoidLines.mp hi).2, Finset.card_empty]
    have := Finset.card_pos.mpr (show (col A x ∩ avoidLines A M).Nonempty from
      ⟨i, Finset.mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hx.1), hi⟩⟩)
    omega
  · rw [Finset.erase_eq_of_notMem (fun h => hi (Finset.mem_inter.mp h).2)]
    have hu := hf M i hne
    have hn : (row A M ∩ row A i).card ≠ 0 := fun ht =>
      hi (mem_avoidLines.mpr ⟨hne, Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp ht)⟩)
    omega

/-- Every clean line in this pencil has a mate other than i, since it meets i at x. -/
theorem pencil_cover (s : Setup q A δ) (hx : Ordinary q A i x) :
    (pencil q A i x).card ≤ ∑ M ∈ Finset.univ.erase i, usage q A i x M := by
  let parts := fun M => pencil q A i x ∩ avoidLines A M
  have hs : pencil q A i x ⊆ (Finset.univ.erase i).biUnion parts := by
    intro L hL
    obtain ⟨hlx, hc⟩ := Finset.mem_inter.mp hL
    obtain ⟨hf, hj⟩ := mem_cleanLines.mp hc
    obtain ⟨M, ha, _⟩ := (CleanMate s.hf s.hb hf hj).1
    have hm : M ≠ i := by
      rintro rfl
      exact Finset.disjoint_left.mp (mem_avoidLines.mp ha).2
        (mem_row.mpr (mem_col.mp (Finset.mem_erase.mp hlx).2)) hx.1
    exact Finset.mem_biUnion.mpr ⟨M, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩,
      Finset.mem_inter.mpr ⟨hL, avoidLines_symm ha⟩⟩
  exact (Finset.card_le_card hs).trans Finset.card_biUnion_le

/-- Direct 15 (16). Reserve one unit per deficient row and an extra unit for each
nonunit row. The budget here is the actual deficit. -/
theorem nonunit_le (s : Setup q A δ) : (X q A \ units q A).card + R q A ≤ δ := by
  have h : ∑ i ∈ X q A, (u q A i - 1) = (δ : ℤ) - R q A := by
    rw [Finset.sum_sub_distrib, s.hd.sum_X s.hb, Finset.sum_const, nsmul_eq_mul, mul_one, R]
  have hl : ((X q A \ units q A).card : ℤ) ≤ ∑ i ∈ X q A, (u q A i - 1) := by
    calc
      _ = ∑ _i ∈ X q A \ units q A, (1 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ X q A \ units q A, (u q A i - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Finset.mem_sdiff, mem_X, mem_units] at hi
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun i hi _ => by have := mem_X.mp hi; omega)
  omega

theorem units_lower (s : Setup q A δ) : 3 ≤ (units q A).card := by
  have h := Finset.card_le_card_sdiff_add_card (s := X q A) (t := units q A)
  have hδ := s.hδ
  have hr := s.hr
  have hl := s.hl
  have hnon := nonunit_le s
  unfold R at hr hl hnon
  omega

end Grid.LargeProof
