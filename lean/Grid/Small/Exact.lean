module

public import Grid.Small.Basic

/-! Direct 14 §5.1. Counting the mates through the full pencil at a fixed
ordinary point, including its own clean lines, rules out an extra point. -/

public section

namespace Grid.Small

variable {q δ : ℕ} {A : Board (n q)} {i x y l N : Fin (n q)}

/-- If two ordinary points miss the same set, a line avoided by an element
of the first pencil is also avoided in the second, still excluding i. -/
private theorem transfer_avoid (h : Hyp q A δ) (hx : Ordinary q A i x) (hy : Ordinary q A i y)
    (he : missedPoints A x = missedPoints A y) (hl : l ∈ (col A x).erase i)
    (ha : N ∈ avoidLines A l) :
    N ∈ ((col A y).erase i).biUnion (avoidLines A) := by
  obtain ⟨hli, hlx⟩ := Finset.mem_erase.mp hl
  have hx' := mem_row.mpr (mem_col.mp hlx)
  have hn : (N,x) ∉ A := fun hn =>
    Finset.disjoint_left.mp (mem_avoidLines.mp ha).2 hx' (mem_row.mpr hn)
  have hni : N ≠ i := fun heq => hn (heq.symm ▸ mem_row.mp hx.1)
  have hn' : (N,y) ∉ A := by
    intro hny
    have hfull := u_eq_zero_iff.mp (h.bound.u_eq_zero (i := N) fun hN =>
      hy.2.2 N hN hni (mem_row.mpr hny))
    have hm := h.free.missed_on_avoiding (q := q) hx' ha hfull
    rw [hx.2.1, he, Finset.disjoint_iff_inter_eq_empty.mp
      (disjoint_missedPoints (mem_row.mpr hny)), Finset.card_empty] at hm
    omega
  have hc : (col A x ∩ avoidLines A N).card = (col A y ∩ avoidLines A N).card := by
    have h1 := h.free.avoid_through (q := q) hn
    have h2 := h.free.avoid_through (q := q) hn'
    rw [hx.2.1, he] at h1
    rw [hy.2.1] at h2
    omega
  have hi : i ∈ col A x ∩ avoidLines A N ↔ i ∈ col A y ∩ avoidLines A N := by
    simp only [Finset.mem_inter, mem_col, mem_row.mp hx.1, mem_row.mp hy.1]
  have hc' : ((col A x ∩ avoidLines A N).erase i).card =
      ((col A y ∩ avoidLines A N).erase i).card := by
    simp only [Finset.card_erase_eq_ite, hc, hi]
  have hex : 0 < ((col A x ∩ avoidLines A N).erase i).card :=
    Finset.card_pos.mpr ⟨l, Finset.mem_erase.mpr ⟨hli,
      Finset.mem_inter.mpr ⟨hlx, avoidLines_symm ha⟩⟩⟩
  rw [hc'] at hex
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hex
  obtain ⟨hmi, hma⟩ := Finset.mem_erase.mp hm
  obtain ⟨hmy, hmn⟩ := Finset.mem_inter.mp hma
  exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_erase.mpr ⟨hmi, hmy⟩, avoidLines_symm hmn⟩

/-- All lines in the pencil except i are full. Their total number of avoidances
is bounded by k−1 plus the actual deficit. -/
private theorem pencil_capacity (h : Hyp q A δ) (hy : Ordinary q A i y) :
    (((col A y).erase i).biUnion (avoidLines A)).card ≤ k q - 1 + δ := by
  let L := (col A y).erase i
  have he := h.free.sum_E_sub_le h.bound h.defect (Finset.erase_subset i (col A y))
  simp only [hy.2.1, sub_zero, add_zero] at he
  have hnum : L.card = k q - 1 := by
    unfold L
    rw [Finset.card_erase_of_mem (mem_col.mpr (mem_row.mp hy.1))]
    exact congrArg (· - 1) (v_eq_zero_iff.mp hy.2.1)
  have hsum : ((∑ j ∈ L, (avoidLines A j).card : ℕ) : ℤ) =
      (L.card : ℤ) + ∑ j ∈ L, E q A j := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ j ∈ L, (1 + E q A j) := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨hji, hjy⟩ := Finset.mem_erase.mp hj
        exact Avoidance h.free (u_eq_zero_iff.mp (h.bound.u_eq_zero fun hJ =>
          hy.2.2 j hJ hji (mem_row.mpr (mem_col.mp hjy))))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply le_trans Finset.card_biUnion_le
  unfold L at hsum hnum
  omega

/-- Count all clean lines at ordinary points of i, including those at y.
Their mates are distinct by §4.1, so the full pencil bound gives
Hᵢ(k−δᵢ) ≤ k−1+δ, the version of (11) including y on both sides. -/
private theorem pencil_count (h : Hyp q A δ)
    (hY : commonMissed q A i ⊆ Y q A)
    (hu : ∀ N, (avoidLines A N ∩ cleanLines q A).card ≤ 1)
    (he : ∀ x, Ordinary q A i x → missedPoints A x = commonMissed q A i)
    (hy : Ordinary q A i y) :
    ((ordinaryPoints q A i).card : ℤ) * ((k q : ℤ) - S q A + u q A i + J q A i)
      ≤ ((k q - 1 + δ : ℕ) : ℤ) := by
  let L := fun x => (col A x).erase i ∩ cleanLines q A
  let M := ((col A y).erase i).biUnion (avoidLines A)
  have hdis : (ordinaryPoints q A i : Set _).PairwiseDisjoint L := by
    intro x hx z hz hxz
    apply Finset.disjoint_left.mpr
    intro j hjx hjz
    obtain ⟨hji, hmx⟩ := Finset.mem_erase.mp (Finset.mem_inter.mp hjx).1
    have hmz := (Finset.mem_erase.mp (Finset.mem_inter.mp hjz).1).2
    exact hji (h.free.row_eq hxz (mem_col.mp hmx) (mem_col.mp hmz)
      (mem_row.mp (mem_ordinaryPoints.mp hx).1) (mem_row.mp (mem_ordinaryPoints.mp hz).1))
  have hsub : (ordinaryPoints q A i).biUnion L ⊆
      M.biUnion (fun N => avoidLines A N ∩ cleanLines q A) := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨hlx, hlc⟩ := Finset.mem_inter.mp hl
    obtain ⟨hr, hj⟩ := mem_cleanLines.mp hlc
    obtain ⟨N, ha⟩ := (CleanMate h.free h.bound hr hj).1.exists
    have ho := mem_ordinaryPoints.mp hx
    have hm := transfer_avoid h ho hy ((he x ho).trans (he y hy).symm) hlx ha
    exact Finset.mem_biUnion.mpr ⟨N, hm, Finset.mem_inter.mpr ⟨avoidLines_symm ha, hlc⟩⟩
  have hcap := (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul M (fun N => avoidLines A N ∩ cleanLines q A) 1
      (fun N _ => hu N))
  rw [mul_one] at hcap
  apply le_trans _ (Int.ofNat_le.mpr (hcap.trans (pencil_capacity h hy)))
  rw [Finset.card_biUnion hdis, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x hx
  have ho := mem_ordinaryPoints.mp hx
  have hmiss : missedPoints A x ⊆ Y q A := (he x ho).symm ▸ hY
  have hclean := ho.clean_other_lower h.free h.bound
  rw [Finset.inter_eq_left.mpr hmiss] at hclean
  have := ho.card_missedPoints h.free h.bound
  unfold L
  omega

/-- The intersection of all ordinary missed sets on a deficient row has
exactly the required size. -/
theorem Hyp.common_exact (h : Hyp q A δ)
    (hy : ∀ i, commonMissed q A i ⊆ Y q A)
    (hu : ∀ N, (avoidLines A N ∩ cleanLines q A).card ≤ 1)
    (hl : ∀ i, u q A i ≤ ((commonMissed q A i).card : ℤ)) :
    ∀ i ∈ X q A, ((commonMissed q A i).card : ℤ) = u q A i := by
  intro i hi
  refine le_antisymm ?_ (hl i)
  by_contra hn
  have he : ∀ x, Ordinary q A i x → missedPoints A x = commonMissed q A i := by
    intro x hx
    have := hx.card_missedPoints h.free h.bound
    exact (Finset.eq_of_subset_of_card_le hx.common_subset (by omega)).symm
  let d := (S q A : ℤ) - u q A i - J q A i
  have hd : 0 ≤ d := by
    have := h.drow i hi
    unfold d
    omega
  have hk : d + 2 ≤ k q := by
    have := h.upper
    have := h.defect.S_le h.bound
    have := mem_X.mp hi
    unfold d
    omega
  have hH : 2 + d ≤ ((ordinaryPoints q A i).card : ℤ) := by
    have := h.ordinary_def hi
    have := h.small
    unfold d
    omega
  obtain ⟨y, hy'⟩ := Finset.card_pos.mp (show 0 < (ordinaryPoints q A i).card by omega)
  have hsum := pencil_count h (hy i) hu he (mem_ordinaryPoints.mp hy')
  have hlow : 2 * (k q : ℤ) ≤
      ((ordinaryPoints q A i).card : ℤ) * ((k q : ℤ) - S q A + u q A i + J q A i) := by
    rw [show (k q : ℤ) - S q A + u q A i + J q A i = k q - d by unfold d; ring]
    apply le_trans _ (mul_le_mul_of_nonneg_right hH (by omega : 0 ≤ (k q : ℤ) - d))
    rw [show (2 + d) * ((k q : ℤ) - d) = 2 * k q + d * (k q - d - 2) by ring]
    exact le_add_of_nonneg_right (mul_nonneg hd (by omega))
  have := h.upper
  omega

end Grid.Small
