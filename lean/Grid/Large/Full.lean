module

public import Grid.Large.Compare
public import Grid.Large.FullUsage

/-! Direct 15 §6.2. A full partner would force too many uses of full mates. -/

public section

namespace Grid.LargeProof

variable {q δ : ℕ} {A : Board (n q)} {i x p M : Fin (n q)}

private theorem inX (hi : u q A i = 1) : i ∈ X q A :=
  mem_X.mpr (by omega)

/-- Equation (19), counting the deficient lines through a full partner. -/
private theorem full_a (s : Setup q A δ) (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hp : p ∈ missedPoints A x) (hv : v q A p = 0) :
    R q A + 1 ≤ a q A p + kappa A i p := by
  have hk := s.hf.kappa_add_card_missed (off_row hx.1 hp)
  have hc := Finset.card_le_card
    (Finset.inter_subset_right (s₁ := row A i) (s₂ := missedPoints A p))
  have hm := Noncollinear s.hf (v_eq_zero_iff.mp hv)
  have hF := s.hd.F_add_R_le s.hb p
  have hd := s.hδ
  unfold u at hi
  omega

/-- Equation (20). At most one full point joins p. Among the others, charge each
nonordinary point to its own deficient line outside the pencil at p. -/
private theorem full_ordinary (s : Setup q A δ) (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hp : p ∈ missedPoints A x) (hv : v q A p = 0) :
    k q ≤ (ordinaryPoints q A i).card + J q A i + kappa A i p := by
  let T := row A i \ Y q A
  let D := X q A \ col A p
  have hDi : i ∈ D := Finset.mem_sdiff.mpr ⟨inX hi, mt mem_col.mp (off_row hx.1 hp)⟩
  have hD := Finset.card_sdiff_add_card_inter (X q A) (col A p)
  rw [Finset.inter_comm] at hD
  change D.card + a q A p = R q A at hD
  have hDe := Finset.card_erase_of_mem hDi
  have hT := Finset.card_sdiff_add_card_inter (row A i) (Y q A)
  change T.card + J q A i = rowDeg A i at hT
  have hjoin : (T \ missedPoints A p).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro z w hz hw
    obtain ⟨ht, hj⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨ht', hj'⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hzr, hzv⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨hwr, hwv⟩ := Finset.mem_sdiff.mp ht'
    exact (s.ht hi hx).2.2 hp hp hzr hwr (s.hb.v_eq_zero hzv) (s.hb.v_eq_zero hwv) hj hj'
  have hrest : ((T ∩ missedPoints A p) \ ordinaryPoints q A i).card ≤ (D.erase i).card := by
    apply s.hf.transpose.pencil_le (x := i) (by
      rw [col_transpose]
      exact Finset.sdiff_subset.trans (Finset.inter_subset_left.trans Finset.sdiff_subset))
      (Finset.notMem_erase _ _)
    intro z hz
    obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hzT, hzmiss⟩ := Finset.mem_inter.mp ht
    obtain ⟨hzr, hzv⟩ := Finset.mem_sdiff.mp hzT
    by_contra hb
    refine hn (mem_ordinaryPoints.mpr ⟨hzr, s.hb.v_eq_zero hzv, ?_⟩)
    intro j hj hji hzj
    have hjp : j ∉ col A p := fun hjp =>
      (mem_missedPoints.mp hzmiss).2 j (mem_col.mp hjp) (mem_row.mp hzj)
    exact hb ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_sdiff.mpr ⟨hj, hjp⟩⟩,
      by rw [row_transpose]; exact mem_col.mpr (mem_row.mp hzj)⟩
  have := full_a s hi hx hp hv
  have hpart := Finset.card_sdiff_add_card_inter T (missedPoints A p)
  have hmiss := Finset.card_le_card_sdiff_add_card
    (s := T ∩ missedPoints A p) (t := ordinaryPoints q A i)
  have hj := ((s.ht hi hx).2.1 hp).2.1
  unfold u at hi
  omega

private theorem full_inter (s : Setup q A δ) (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hp : p ∈ missedPoints A x) (hv : v q A p = 0) :
    (missedPoints A x ∩ Y q A).card = 1 := by
  have h1 := s.hone (inX hi) hx
  have h2 := hx.card_missedPoints s.hf s.hb
  have h3 := Finset.card_sdiff_add_card_inter (missedPoints A x) (Y q A)
  have h4 : 0 < (missedPoints A x \ Y q A).card := Finset.card_pos.mpr
    ⟨p, Finset.mem_sdiff.mpr ⟨hp, fun hy => (mem_Y.mp hy).ne hv.symm⟩⟩
  omega

private def HasFull (q : ℕ) (A : Board (n q)) (i : Fin (n q)) : Prop :=
  u q A i = 1 ∧ ∃ x, Ordinary q A i x ∧ ∃ p ∈ missedPoints A x, v q A p = 0

private def usedUnits (q : ℕ) (A : Board (n q)) (i x : Fin (n q)) : Finset (Fin (n q)) :=
  (units q A).filter fun M => 0 < usage q A i x M

/-- Two distinct points share at most one deficient line. Apply (19) twice. -/
private theorem full_pair (s : Setup q A δ) (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hp : p ∈ missedPoints A x) (hv : v q A p = 0) (hm : u q A M = 1)
    {z p' : Fin (n q)} (hz : Ordinary q A M z) (hp' : p' ∈ missedPoints A z)
    (hv' : v q A p' = 0) (hne : p ≠ p') :
    R q A ≤ J q A i + J q A M + 1 := by
  have h1 := full_a s hi hx hp hv
  have h2 := full_a s hm hz hp' hv'
  have h3 := ((s.ht hi hx).2.1 hp).2.2
  have h4 := ((s.ht hm hz).2.1 hp').2.2
  let T := fun b => col A b ∩ X q A
  have hu : (T p ∪ T p').card ≤ R q A :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hc : (T p ∩ T p').card ≤ 1 :=
    (Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_left
      Finset.inter_subset_left)).trans (free_iff_cols.mp s.hf p p' hne)
  have he := Finset.card_union_add_card_inter (T p) (T p')
  change _ = a q A p + a q A p' at he
  omega

/-- A used unit mate must itself have a full partner. At a minimizing i,
(22+) and the incidence bound force R=S and determine the mate's J. -/
private theorem used_size (s : Setup q A δ) (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hp : p ∈ missedPoints A x) (hv : v q A p = 0)
    (hmin : ∀ j, HasFull q A j → J q A i ≤ J q A j) (hM : M ∈ usedUnits q A i x) :
    R q A = S q A ∧ 2 * J q A i + 1 ≤ S q A ∧ S q A ≤ 2 * J q A M + 1 := by
  obtain ⟨hu, huse⟩ := Finset.mem_filter.mp hM
  have hm := mem_units.mp hu
  have hmp := through_partner s hp hv huse
  have hne : M ≠ i := fun he => off_row hx.1 hp (he ▸ mem_row.mp hmp)
  obtain ⟨z, hz⟩ := s.ho (inX hm)
  have hupp := usage_le s hi hx (inX hm) hz
  obtain ⟨p', hp'⟩ := Finset.card_pos.mp (huse.trans_le hupp)
  obtain ⟨hp', hn⟩ := Finset.mem_sdiff.mp hp'
  have hv' := s.hb.v_eq_zero hn
  have hpp : p ≠ p' := fun he => off_row hz.1 hp' (he ▸ mem_row.mp hmp)
  have hpair := full_pair s hi hx hp hv hm hz hp' hv' hpp
  have hmin' := hmin M ⟨hm, z, hz, p', hp', hv'⟩
  have he := compare_units s hi hx hm hne hz
  have hc : 0 < (row A M ∩ (missedPoints A x \ Y q A)).card := Finset.card_pos.mpr
    ⟨p, Finset.mem_inter.mpr ⟨hmp, Finset.mem_sdiff.mpr ⟨hp, fun hy => (mem_Y.mp hy).ne hv.symm⟩⟩⟩
  rw [full_inter s hi hx hp hv, full_inter s hm hz hp' hv'] at he
  have hr := s.hr
  omega

private theorem used_bound (s : Setup q A δ) (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hp : p ∈ missedPoints A x) (hv : v q A p = 0)
    (hmin : ∀ j, HasFull q A j → J q A i ≤ J q A j) (h : (usedUnits q A i x).Nonempty) :
    (usedUnits q A i x).card ≤ 2 ∧ 2 * J q A i + 1 ≤ S q A := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨he, hj, _⟩ := used_size s hi hx hp hv hmin hM
  refine ⟨?_, hj⟩
  let C := usedUnits q A i x
  let T := fun m => row A m ∩ Y q A
  have hdisj : (C : Set _).PairwiseDisjoint T := by
    intro m h₁ m' h₂ hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have h₁' := through_partner s hp hv (Finset.mem_filter.mp h₁).2
    have h₂' := through_partner s hp hv (Finset.mem_filter.mp h₂).2
    obtain ⟨hmz, hzy⟩ := Finset.mem_inter.mp hz
    have hzp := s.hf.col_eq hne (mem_row.mp hmz) (mem_row.mp (Finset.mem_inter.mp hz').1)
      (mem_row.mp h₁') (mem_row.mp h₂')
    exact (mem_Y.mp (hzp ▸ hzy : p ∈ Y q A)).ne hv.symm
  have hsum : (∑ m ∈ C, J q A m) ≤ S q A := by
    change (∑ m ∈ C, (T m).card) ≤ _
    rw [← Finset.card_biUnion hdisj]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨_, _, hzm⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_inter.mp hzm).2
  have htotal : (∑ _ ∈ C, (S q A - 1)) ≤ ∑ m ∈ C, 2 * J q A m := by
    apply Finset.sum_le_sum
    intro m hm
    have := (used_size s hi hx hp hv hmin hm).2.2
    omega
  rw [Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum] at htotal
  change C.card ≤ 2
  by_contra! hc
  have hmul := Nat.mul_le_mul_right (S q A - 1) (show 3 ≤ C.card by omega)
  have hq : 8 ≤ k q := Nat.succ_le_succ s.hq
  have hl := s.hl
  omega

/-- Every deficient mate is charged at most once. Only the used units cost
anything in the unit part of this sum. -/
private theorem pencil_bound (s : Setup q A δ) (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hp : p ∈ missedPoints A x) (hv : v q A p = 0) :
    J q A i + 3 ≤ (∑ M ∈ Finset.univ \ X q A, usage q A i x M) + (usedUnits q A i x).card := by
  have hone : ∀ M ∈ X q A, usage q A i x M ≤ 1 := by
    intro M hm
    obtain ⟨z, hz⟩ := s.ho hm
    exact (usage_le s hi hx hm hz).trans (s.hone hm hz)
  have hnon : ∑ M ∈ X q A \ units q A, usage q A i x M ≤ (X q A \ units q A).card := by
    simpa using Finset.sum_le_card_nsmul (X q A \ units q A) (usage q A i x) 1
      (fun M h => hone M (Finset.mem_sdiff.mp h).1)
  have hunit : ∑ M ∈ units q A, usage q A i x M ≤ (usedUnits q A i x).card := by
    have he : ∑ M ∈ usedUnits q A i x, usage q A i x M = ∑ M ∈ units q A, usage q A i x M := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro M hm hn
      exact Nat.eq_zero_of_not_pos fun h => hn (Finset.mem_filter.mpr ⟨hm, h⟩)
    rw [← he]
    simpa using Finset.sum_le_card_nsmul (usedUnits q A i x) (usage q A i x) 1
      (fun M h => hone M (inX (mem_units.mp (Finset.mem_filter.mp h).1)))
  have hsum := (pencil_cover s hx).trans
    (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
  rw [← Finset.sum_sdiff (Finset.subset_univ (X q A)),
    ← Finset.sum_sdiff (show units q A ⊆ X q A from Finset.filter_subset _ _)] at hsum
  have hlow := hx.clean_other_lower s.hf s.hb
  rw [full_inter s hi hx hp hv] at hlow
  have hsize := nonunit_le s
  have hδ := s.hδ
  have hr := s.hr
  unfold pencil at hsum
  omega

/-- Direct 15 §6.2. Choose a unit line of least J among those with a full partner. -/
theorem both_def (s : Setup q A δ) : BothDef q A := by
  classical
  intro j y hj hy b hb
  by_contra hn
  let B := Finset.univ.filter (HasFull q A)
  have hjB : j ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, y, hy, b, hb, s.hb.v_eq_zero hn⟩
  obtain ⟨i, hiB, hmin⟩ := Finset.exists_min_image B (J q A) ⟨j, hjB⟩
  obtain ⟨hi, x, hx, p, hp, hv⟩ := (Finset.mem_filter.mp hiB).2
  have hmi : ∀ j, HasFull q A j → J q A i ≤ J q A j :=
    fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hk := ((s.ht hi hx).2.1 hp).2.2
  obtain ⟨hm, hcost⟩ := full_usage s hi hx hp hv
  have hl := pencil_bound s hi hx hp hv
  obtain ⟨hc, hJ⟩ := used_bound s hi hx hp hv hmi (Finset.card_pos.mp (by omega))
  have hcount := full_ordinary s hi hx hp hv
  have hs := s.hd.S_le s.hb
  have hd := s.hδ
  have hprod := (Nat.mul_le_mul_right ((ordinaryPoints q A i).card - 1)
    (show J q A i + 1 ≤ ∑ M ∈ Finset.univ \ X q A, usage q A i x M by omega)).trans hcost
  rw [Nat.add_mul, Nat.one_mul] at hprod
  have := Nat.mul_le_mul_left (J q A i) (show 2 ≤ (ordinaryPoints q A i).card - 1 by omega)
  omega

end Grid.LargeProof
