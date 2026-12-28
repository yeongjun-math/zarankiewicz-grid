module

public import Grid.Large.Lambda

/-! Direct 15 §6.2. Count uses of a full mate, including repeated uses at a fixed point. -/

public section
namespace Grid.LargeProof

variable {q δ : ℕ} {A : Board (n q)} {i x p M : Fin (n q)}

private theorem usage_sub :
    usage q A i x M ≤ ((col A x).erase i ∩ avoidLines A M).card :=
  Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_left (Finset.Subset.refl _))

/-- Every mate used at x contains every full partner of x. -/
theorem through_partner (s : Setup q A δ) (hp : p ∈ missedPoints A x)
    (hv : v q A p = 0) (hM : 0 < usage q A i x M) : p ∈ row A M := by
  obtain ⟨L, hL⟩ := Finset.card_pos.mp hM
  obtain ⟨hc, ha⟩ := Finset.mem_inter.mp hL
  obtain ⟨hLx, hcl⟩ := Finset.mem_inter.mp hc
  obtain ⟨hf, hj⟩ := mem_cleanLines.mp hcl
  have hxL := mem_row.mpr (mem_col.mp (Finset.mem_erase.mp hLx).2)
  exact (CleanMate s.hf s.hb hf hj).2 M (avoidLines_symm ha) x hxL p
    (mem_missedPoints.mp hp) (v_eq_zero_iff.mp hv)

private theorem full_support (s : Setup q A δ)
    (hp : p ∈ missedPoints A x) (hv : v q A p = 0) :
    (∑ M ∈ Finset.univ \ X q A, usage q A i x M) =
      ∑ M ∈ col A p \ X q A, usage q A i x M := by
  symm
  apply Finset.sum_subset
  · intro M hm
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hm).2⟩
  intro M hm hn
  by_contra h
  have hpM := through_partner s hp hv (Nat.pos_of_ne_zero h)
  exact hn (Finset.mem_sdiff.mpr ⟨mem_col.mpr (mem_row.mp hpM), (Finset.mem_sdiff.mp hm).2⟩)

/-- Through p, a full mate can use a joined point of i and the other partner.
Each such point occurs on at most one of these mates. -/
private theorem full_count (s : Setup q A δ) (hi : u q A i = 1)
    (hx : Ordinary q A i x) (hp : p ∈ missedPoints A x) :
    (∑ M ∈ col A p \ X q A, usage q A i x M) ≤ kappa A i p + 1 := by
  let T := (row A i \ missedPoints A p) ∪ (missedPoints A x).erase p
  let parts := fun M => row A M ∩ T
  have hpout : p ∉ T := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact off_row hx.1 hp (mem_row.mp (Finset.mem_sdiff.mp h).1)
    · exact Finset.notMem_erase _ _ h
  have hdis : ((col A p \ X q A : Finset _) : Set _).PairwiseDisjoint parts := by
    intro M hm N hn hne
    apply Finset.disjoint_left.mpr
    intro z hzm hzn
    have he := s.hf.col_eq hne (mem_row.mp (Finset.mem_inter.mp hzm).1)
      (mem_row.mp (Finset.mem_inter.mp hzn).1) (mem_col.mp (Finset.mem_sdiff.mp hm).1)
      (mem_col.mp (Finset.mem_sdiff.mp hn).1)
    exact hpout (he ▸ (Finset.mem_inter.mp hzm).2)
  calc
    _ ≤ ∑ M ∈ col A p \ X q A, (parts M).card := by
      apply Finset.sum_le_sum
      intro M hm
      obtain ⟨hMp, hMf⟩ := Finset.mem_sdiff.mp hm
      have hu := s.hb.u_eq_zero hMf
      have he : (M,x) ∉ A := fun h => (mem_missedPoints.mp hp).2 M h (mem_col.mp hMp)
      have hsub : row A M ∩ (row A i ∪ missedPoints A x) ⊆ insert p (parts M) := by
        intro z hz
        obtain ⟨hzM, hz'⟩ := Finset.mem_inter.mp hz
        by_cases hzp : z = p
        · exact Finset.mem_insert.mpr (Or.inl hzp)
        refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hzM, Finset.mem_union.mpr ?_⟩)
        rcases Finset.mem_union.mp hz' with h | h
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨h, fun hno =>
            (mem_missedPoints.mp hno).2 M (mem_col.mp hMp) (mem_row.mp hzM)⟩)
        · exact Or.inr (Finset.mem_erase.mpr ⟨hzp, h⟩)
      have hb := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hl := lambda_count s.hf hx he
      exact usage_sub.trans (by omega)
    _ = ((col A p \ X q A).biUnion parts).card := (Finset.card_biUnion hdis).symm
    _ ≤ T.card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨M, _, h⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_inter.mp h).2
    _ ≤ _ := by
      have hk := s.hf.kappa_add_card_missed (off_row hx.1 hp)
      unfold rowDeg at hk
      have hc := Finset.card_sdiff_add_card_inter (row A i) (missedPoints A p)
      have hcount := hx.card_missedPoints s.hf s.hb
      apply (Finset.card_union_le _ _).trans
      rw [Finset.card_erase_of_mem hp]
      omega

/-- Formula (18) gives the same count at every ordinary point. For each other
ordinary point it suffices to count all avoiding lines, even nonclean ones. -/
private theorem full_cost (s : Setup q A δ) (hi : u q A i = 1)
    (hx : Ordinary q A i x) (hp : p ∈ missedPoints A x) (hm : M ∈ col A p \ X q A) :
    ((usage q A i x M * ((ordinaryPoints q A i).card - 1) : ℕ) : ℤ) ≤ E q A M := by
  obtain ⟨hMp, hMf⟩ := Finset.mem_sdiff.mp hm
  have hu := s.hb.u_eq_zero hMf
  let parts := fun z => (col A z).erase i ∩ avoidLines A M
  have hdis : (ordinaryPoints q A i : Set _).PairwiseDisjoint parts := by
    intro z hz w hw hne
    apply Finset.disjoint_left.mpr
    intro L hlz hlw
    obtain ⟨hli, hl⟩ := Finset.mem_erase.mp (Finset.mem_inter.mp hlz).1
    exact hli (s.hf.row_eq hne (mem_col.mp hl)
      (mem_col.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hlw).1).2)
      (mem_row.mp (mem_ordinaryPoints.mp hz).1) (mem_row.mp (mem_ordinaryPoints.mp hw).1))
  have he : (M,x) ∉ A := fun h => (mem_missedPoints.mp hp).2 M h (mem_col.mp hMp)
  have hcount : (ordinaryPoints q A i).card * usage q A i x M ≤ (avoidLines A M).card := by
    calc
      _ = ∑ _z ∈ ordinaryPoints q A i, usage q A i x M :=
        (Finset.sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ z ∈ ordinaryPoints q A i, (parts z).card := by
        apply Finset.sum_le_sum
        intro z hz
        have hzo := mem_ordinaryPoints.mp hz
        have hsame := (s.ht hi hx).1 hzo
        have hpz : p ∈ missedPoints A z := hsame ▸ hp
        have hez : (M,z) ∉ A := fun h => (mem_missedPoints.mp hpz).2 M h (mem_col.mp hMp)
        have hl := lambda_count s.hf hx he
        rw [hsame, ← lambda_count s.hf hzo hez] at hl
        unfold parts
        exact usage_sub.trans (by omega)
      _ = ((ordinaryPoints q A i).biUnion parts).card := (Finset.card_biUnion hdis).symm
      _ ≤ _ := by
        apply Finset.card_le_card
        intro L hL
        obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hL
        exact (Finset.mem_inter.mp h).2
  have havoid := Avoidance s.hf (u_eq_zero_iff.mp hu)
  have hn := s.hb.J_le_E M
  rw [Nat.mul_comm] at hcount
  rw [Nat.mul_sub, Nat.mul_one]
  by_cases h : usage q A i x M = 0
  · rw [h, Nat.zero_mul]
    omega
  · omega

/-- The two bounds on the number of clean lines at x with full mates.
The product estimate is direct 15 (21), with the actual deficit on the right. -/
theorem full_usage (s : Setup q A δ) (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hp : p ∈ missedPoints A x) (hv : v q A p = 0) :
    (∑ M ∈ Finset.univ \ X q A, usage q A i x M) ≤ kappa A i p + 1 ∧
    (∑ M ∈ Finset.univ \ X q A, usage q A i x M) * ((ordinaryPoints q A i).card - 1) ≤ δ := by
  rw [full_support s hp hv]
  refine ⟨full_count s hi hx hp, ?_⟩
  have hsum : (∑ M ∈ col A p \ X q A, E q A M) ≤ δ := by
    have h := s.hf.sum_E_sub_le s.hb s.hd
      (Finset.sdiff_subset (s := col A p) (t := X q A))
    simp only [hv, sub_zero, add_zero] at h
    omega
  rw [Finset.sum_mul]
  apply Int.ofNat_le.mp
  rw [Nat.cast_sum]
  exact (Finset.sum_le_sum fun M hm => full_cost s hi hx hp hm).trans hsum

end Grid.LargeProof
