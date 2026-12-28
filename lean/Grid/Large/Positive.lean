module

public import Grid.Large.Pencil
public import Grid.Large.PositiveFour

/-! Direct 15 §3.2. A unit line with no deficient points would force
equal coverage by the two partners. Separate four full avoiding lines
from the case of more than four. -/

public section

namespace Grid.LargeProof

variable {q δ : ℕ} {A : Board (n q)} {i x p b : Fin (n q)}

private theorem unit_line_count (hf : Free A) (hb : Bounded (k q) A)
    (hi : u q A i = 1) (hJ : J q A i = 0) :
    (fullAvoidLines q A i).card + (avoidLines A i ∩ X q A).card = k q := by
  have h := hf.card_fullAvoidLines hb i
  rw [hi, mul_one, hb.E_eq_zero hJ] at h
  omega

/-- A family of other lines meeting i has total deficit at most m − 4,
after reserving one unit each for i and the deficient avoiding lines. -/
private theorem meeting_cost (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hi : u q A i = 1) (hJ : J q A i = 0)
    {L : Finset (Fin (n q))} (hL : i ∉ L) (hdis : Disjoint L (avoidLines A i)) :
    (∑ y ∈ L, u q A y) + 4 ≤ ((fullAvoidLines q A i).card : ℤ) := by
  have hw : avoidLines A i ∩ X q A ⊆ X q A \ insert i L := by
    intro j hj
    obtain ⟨ha, hX⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_sdiff.mpr ⟨hX, fun h =>
      Finset.disjoint_left.mp hdis
        ((Finset.mem_insert.mp h).resolve_left (mem_avoidLines.mp ha).1.symm) ha⟩
  have h := hd.sum_u_add_outside hb (insert i L)
  rw [Finset.sum_insert hL, hi] at h
  have := Finset.card_le_card hw
  have := unit_line_count hf hb hi hJ
  omega

private theorem joined_count (hf : Free A) (he : (i,p) ∉ A) :
    (row A i \ missedPoints A p).card = kappa A i p := by
  simpa only [links, col_transpose, avoidLines_transpose, kappa_transpose] using
    card_links hf.transpose (mt mem_transpose.mp he)

/-- Each of the j joined points costs at least r − 2 units in addition
to i. Hence j(r − 2) ≤ m − 4, with j ≥ 2. -/
private theorem partner_limit (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hi : u q A i = 1) (hJ : J q A i = 0)
    (he : (i,p) ∉ A) (hj : 2 ≤ kappa A i p) :
    2 * r q A i p ≤ (fullAvoidLines q A i).card ∧
    (2 * r q A i p = (fullAvoidLines q A i).card →
      4 < (fullAvoidLines q A i).card → kappa A i p = 2) := by
  let T := row A i \ missedPoints A p
  have hT : T ⊆ row A i := Finset.sdiff_subset
  have hh := hf.sum_F_sub_le hb hd hT
  have hlow : (∑ _z ∈ T, ((r q A i p : ℤ) - 2)) ≤ ∑ z ∈ T, (F q A z - u q A i) := by
    apply Finset.sum_le_sum
    intro z hz
    have hv := hb.v_eq_zero (Finset.disjoint_left.mp (J_eq_zero_iff.mp hJ) (hT hz))
    have := r_le_F hf he (hT hz) hv (Finset.mem_sdiff.mp hz).2
    omega
  rw [Finset.sum_const, nsmul_eq_mul, show T.card = kappa A i p from joined_count hf he] at hlow
  have := unit_line_count hf hb hi hJ
  have hm := meeting_cost hf hb hd hδ hi hJ (L := ∅) (by simp) (by simp)
  rw [Finset.sum_empty] at hm
  by_cases hr : r q A i p ≤ 2
  · omega
  have hmul := mul_nonneg (show 0 ≤ (kappa A i p : ℤ) - 2 by omega)
    (show 0 ≤ (r q A i p : ℤ) - 2 by omega)
  rw [sub_mul] at hmul
  refine ⟨by omega, fun heq _ => ?_⟩
  by_contra hn
  have hpos := mul_pos (show 0 < (kappa A i p : ℤ) - 2 by omega)
    (show 0 < (r q A i p : ℤ) - 2 by omega)
  rw [sub_mul] at hpos
  omega

private theorem partners_equal (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q)
    (ht : ∀ ⦃i p⦄, (i,p) ∉ A → u q A i = 1 → 2 ≤ kappa A i p)
    (hi : u q A i = 1) (hJ : J q A i = 0) (hx : Ordinary q A i x)
    (hp : p ∈ missedPoints A x) :
    2 * r q A i p = (fullAvoidLines q A i).card ∧
    (4 < (fullAvoidLines q A i).card → kappa A i p = 2) := by
  have htwo : (missedPoints A x).card = 2 := by
    have := hx.card_missedPoints hf hb
    omega
  obtain ⟨b, hb', hbp⟩ := Finset.exists_mem_ne (show 1 < (missedPoints A x).card by omega) p
  have heq : missedPoints A x = {p,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hb')
    · rw [Finset.card_pair hbp.symm, htwo]
  have hcov := hx.cover hf
  rw [heq, Finset.sum_pair hbp.symm] at hcov
  change (fullAvoidLines q A i).card ≤ r q A i p + r q A i b at hcov
  have he := off_row hx.1 hp
  have he' := off_row hx.1 hb'
  obtain ⟨h1, h2⟩ := partner_limit hf hb hd hδ hi hJ he (ht he hi)
  have h3 := (partner_limit hf hb hd hδ hi hJ he' (ht he' hi)).1
  exact ⟨by omega, h2 (by omega)⟩

private theorem not_negative_of_r (hr : 0 < r q A i p) : p ∉ negPts q A i := by
  intro hn
  have hsub : col A p ∩ fullAvoidLines q A i ⊆ col A p ∩ avoidLines A i :=
    Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.filter_subset _ _)
  have h := Finset.card_le_card hsub
  rw [(Finset.mem_filter.mp hn).2] at h
  unfold r at hr
  omega

private theorem negative_budget (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hp : p ∉ negPts q A i) (hb' : b ∉ negPts q A i) (hne : p ≠ b) :
    ((negPts q A i).card : ℤ) + v q A p + v q A b ≤ δ := by
  have hs : negPts q A i ⊆ Y q A \ {p,b} := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hp hz
    · exact hb' hz
  have h := hd.sum_v_add_outside hb {p,b}
  rw [Finset.sum_pair hne] at h
  have := Finset.card_le_card hs
  omega

private theorem no_self_link (he : (i,p) ∉ A) : i ∉ links A i p :=
  fun h => he (mem_col.mp (Finset.mem_sdiff.mp h).1)

private theorem disjoint_links_avoid (A : Board (n q)) (i p) :
    Disjoint (links A i p) (avoidLines A i) :=
  Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2

/-- A shared connector would have to spend all the remaining deficit.
A different joined point would then meet the upper bound 2 for r. -/
private theorem separate_links (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q)
    (hi : u q A i = 1) (hJ : J q A i = 0)
    (hep : (i,p) ∉ A) (heb : (i,b) ∉ A) (hne : p ≠ b)
    (hjp : kappa A i p = 2) (hjb : kappa A i b = 2)
    (hrp : 2 < r q A i p) (hrb : 2 < r q A i b) :
    Disjoint (links A i p) (links A i b) := by
  apply Finset.disjoint_left.mpr
  intro y hyp hyb
  have hT : ({p,b} : Finset _) ⊆ row A y \ row A i := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_sdiff.mpr ⟨mem_row.mpr (mem_col.mp (Finset.mem_sdiff.mp hyp).1),
        mt mem_row.mp hep⟩
    · rw [Finset.mem_singleton.mp hz]
      exact Finset.mem_sdiff.mpr ⟨mem_row.mpr (mem_col.mp (Finset.mem_sdiff.mp hyb).1),
        mt mem_row.mp heb⟩
  have h := v1 hf hb hi hep hyp hT
  rw [Finset.sum_pair hne, hjp, hjb, hb.E_eq_zero hJ] at h
  have := Finset.card_le_card (show (row A y \ {p,b}) ∩ negPts q A i ⊆ negPts q A i
    from Finset.inter_subset_right)
  have hneg := negative_budget hb hd (not_negative_of_r (by omega : 0 < r q A i p))
    (not_negative_of_r (by omega : 0 < r q A i b)) hne
  have hex : ∃ z ∈ row A i \ missedPoints A p, z ∉ row A y := by
    by_contra hn
    have hsub : row A i \ missedPoints A p ⊆ row A i ∩ row A y :=
      fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz).1,
        Classical.byContradiction fun hzy => hn ⟨z, hz, hzy⟩⟩
    have hy : i ≠ y := fun e => no_self_link hep (e.symm ▸ hyp)
    have hh := (Finset.card_le_card hsub).trans (hf i y hy)
    rw [joined_count hf hep, hjp] at hh
    omega
  obtain ⟨z, hz, hzy⟩ := hex
  obtain ⟨hz', hnz⟩ := Finset.mem_sdiff.mp hz
  have hv := hb.v_eq_zero (Finset.disjoint_left.mp (J_eq_zero_iff.mp hJ) hz')
  have hF := hd.F_add_u_le hb (mt mem_row.mpr hzy)
  have hr := r_le_F hf hep hz' hv hnz
  omega

/-- With m > 4 the two pairs of connecting lines are disjoint.
Adding their V1 bounds would force 2(k − 3) ≤ m ≤ k. -/
private theorem many_false (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q)
    (ht : ∀ ⦃i p⦄, (i,p) ∉ A → u q A i = 1 → 2 ≤ kappa A i p)
    (hi : u q A i = 1) (hJ : J q A i = 0) (hm : 4 < (fullAvoidLines q A i).card) :
    False := by
  have hex : ∃ x, Ordinary q A i x := by
    have h := hf.ordinary_lower hb i
    have hle : ((X q A).erase i).card ≤ R q A := Finset.card_le_card (Finset.erase_subset _ _)
    have := hd.R_le hb
    have hpos : 0 < (ordinaryPoints q A i).card := by
      unfold u at hi
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, mem_ordinaryPoints.mp hx⟩
  obtain ⟨x, hx⟩ := hex
  have htwo : (missedPoints A x).card = 2 := by
    have := hx.card_missedPoints hf hb
    omega
  obtain ⟨p, b, hne, hpair⟩ := Finset.card_eq_two.mp htwo
  have hp : p ∈ missedPoints A x := by rw [hpair]; simp
  have hb' : b ∈ missedPoints A x := by rw [hpair]; simp
  obtain ⟨hrp, hjp⟩ := partners_equal hf hb hd hδ ht hi hJ hx hp
  obtain ⟨hrb, hjb⟩ := partners_equal hf hb hd hδ ht hi hJ hx hb'
  specialize hjp hm
  specialize hjb hm
  have hep := off_row hx.1 hp
  have heb := off_row hx.1 hb'
  have hnp := not_negative_of_r (by omega : 0 < r q A i p)
  have hnb := not_negative_of_r (by omega : 0 < r q A i b)
  have hsep := separate_links hf hb hd hδ hi hJ hep heb hne hjp hjb (by omega) (by omega)
  have hL : i ∉ links A i p ∪ links A i b :=
    fun h => (Finset.mem_union.mp h).elim (no_self_link hep) (no_self_link heb)
  have hcost := meeting_cost hf hb hd hδ hi hJ hL
    (Finset.disjoint_union_left.mpr ⟨disjoint_links_avoid A i p, disjoint_links_avoid A i b⟩)
  rw [Finset.sum_union hsep] at hcost
  have hvp := v1_sum hf hb hi hep hnp (Finset.Subset.refl _)
  have hvb := v1_sum hf hb hi heb hnb (Finset.Subset.refl _)
  rw [card_links hf hep, hjp, hb.E_eq_zero hJ, Nat.cast_ofNat] at hvp
  rw [card_links hf heb, hjb, hb.E_eq_zero hJ, Nat.cast_ofNat] at hvb
  have := negative_budget hb hd hnp hnb hne
  have := unit_line_count hf hb hi hJ
  have hk : 8 ≤ k q := by unfold k; omega
  omega

/-- For m = 4 a candidate has two full avoiding lines and at most one
deficient avoiding line. Equality forces all other candidates to be full. -/
private theorem candidate_avoid (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q)
    (hi : u q A i = 1) (hJ : J q A i = 0) (hm : (fullAvoidLines q A i).card = 4)
    (he : (i,p) ∉ A) (hj : 2 ≤ kappa A i p) (hr : r q A i p = 2) :
    (col A p ∩ avoidLines A i).card ≤ 3 ∧
    ((col A p ∩ avoidLines A i).card = 3 →
      ∀ b, b ∉ negPts q A i → b ≠ p → v q A b = 0) := by
  have hnp := not_negative_of_r (by omega : 0 < r q A i p)
  have hcost := meeting_cost hf hb hd hδ hi hJ (no_self_link he) (disjoint_links_avoid A i p)
  have hv := v1_sum hf hb hi he hnp (Finset.Subset.refl _)
  rw [card_links hf he, hb.E_eq_zero hJ, sub_zero] at hv
  have havoid := hf.kappa_add_card_avoid he
  have heq : (k q : ℤ) - 2 - v q A p - kappa A i p =
      ((col A p ∩ avoidLines A i).card : ℤ) - 2 := by unfold v; omega
  rw [heq] at hv
  have hn : ((negPts q A i).card : ℤ) + v q A p ≤ δ := by
    have hs : negPts q A i ⊆ Y q A \ {p} := by
      intro z hz
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1,
        fun hez => hnp ((Finset.mem_singleton.mp hez) ▸ hz)⟩
    have := Finset.card_le_card hs
    have h := hd.sum_v_add_outside hb {p}
    rw [Finset.sum_singleton] at h
    omega
  constructor
  · by_contra h
    have hmul := mul_pos (show 0 < (kappa A i p : ℤ) - 1 by omega)
      (show 0 < ((col A p ∩ avoidLines A i).card : ℤ) - 2 - 1 by omega)
    rw [sub_mul, mul_sub (kappa A i p : ℤ), mul_one, one_mul] at hmul
    omega
  · intro ha b hnb hbp
    have := negative_budget hb hd hnp hnb hbp.symm
    have := hb.v_nonneg b
    rw [ha, show (↑(3:ℕ) : ℤ) - 2 = 1 by omega, mul_one] at hv
    omega

/-- A unit line has a deficient point. This step uses the path bound
in the row direction, derived earlier from both unit implications. -/
theorem unit_pos (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q)
    (ht : ∀ ⦃i p⦄, (i,p) ∉ A → u q A i = 1 → 2 ≤ kappa A i p)
    {i : Fin (n q)} (hi : u q A i = 1) : 0 < J q A i := by
  by_contra hn
  have hJ := Nat.eq_zero_of_not_pos hn
  have hm : (fullAvoidLines q A i).card = 4 := by
    have h := meeting_cost hf hb hd hδ hi hJ (L := ∅) (by simp) (by simp)
    rw [Finset.sum_empty] at h
    exact le_antisymm (le_of_not_gt (many_false hq hf hb hd hδ ht hi hJ)) (by omega)
  have ho : ∀ x ∈ row A i, Ordinary q A i x := by
    intro x hx
    refine ⟨hx, hb.v_eq_zero (Finset.disjoint_left.mp (J_eq_zero_iff.mp hJ) hx), ?_⟩
    intro y hy hne hyx
    have hdis : Disjoint ({y} : Finset _) (avoidLines A i) := by
      rw [Finset.disjoint_singleton_left]
      exact fun h => Finset.disjoint_left.mp (mem_avoidLines.mp h).2 hx hyx
    have hc := meeting_cost hf hb hd hδ hi hJ (by simpa using hne.symm) hdis
    rw [Finset.sum_singleton] at hc
    have := mem_X.mp hy
    omega
  have hrc : ∀ ⦃x p⦄, x ∈ row A i → p ∈ missedPoints A x → r q A i p = 2 := by
    intro x p hx hp
    have := (partners_equal hf hb hd hδ ht hi hJ (ho x hx) hp).1
    omega
  apply four_false hq hf hb hd hδ hi hm ho
  intro x p hx hp
  have he := off_row hx hp
  obtain ⟨ha, hb'⟩ := candidate_avoid hf hb hd hδ hi hJ hm he (ht he hi) (hrc hx hp)
  refine ⟨hrc hx hp, ha, fun h z b hz hbz hbp => hb' h b ?_ hbp⟩
  exact not_negative_of_r (by rw [hrc hz hbz]; omega)

end Grid.LargeProof
