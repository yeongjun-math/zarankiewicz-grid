module

public import Grid.Large.Rigid
public import Grid.Large.Lambda

/-!
Direct 15 §6.3, after (25). Count both full intersections with the weight
2(u − 1) on each deficient line. This gives one bound covering both δ = S
and δ > S without any vacancy hypothesis on the columns.
-/

public section
namespace Grid.LargeProof

variable {q δ : ℕ} {A : Board (n q)} {i j x p z z' : Fin (n q)}

/-- Every deficient point outside the unit line costs exactly one unit. -/
private theorem row_weight (s : Setup q A δ) (hr : Rigid q A δ) (hi : u q A i = 1) :
    E q A i + S q A = (δ : ℤ) + J q A i := by
  have hc := Finset.card_sdiff_add_card_inter (Y q A) (row A i)
  rw [Finset.inter_comm] at hc
  have hsum := Finset.sum_inter_add_sum_sdiff (Y q A) (row A i) (v q A)
  have hin : ∑ p ∈ Y q A ∩ row A i, v q A p = E q A i := by
    apply Finset.sum_subset Finset.inter_subset_right
    exact fun p hp hn => s.hb.v_eq_zero fun hy => hn (Finset.mem_inter.mpr ⟨hy, hp⟩)
  have hout : ∑ p ∈ Y q A \ row A i, v q A p = ((Y q A \ row A i).card : ℤ) := by
    calc
      _ = ∑ _p ∈ Y q A \ row A i, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hp
        exact hr.outside hi hy (mt mem_row.mpr hn)
      _ = _ := by simp
  rw [hin, hout, s.hd.sum_Y s.hb] at hsum
  unfold S J
  omega

/-- The two partners cover the full avoiding lines, so one covers at least half. -/
private theorem large_partner (s : Setup q A δ) (hi : u q A i = 1)
    (hx : Ordinary q A i x) :
    ∃ p ∈ missedPoints A x, (fullAvoidLines q A i).card ≤ 2 * r q A i p := by
  have hc := hx.card_missedPoints s.hf s.hb
  obtain ⟨p, b, hne, hp⟩ := Finset.card_eq_two.mp
    (show (missedPoints A x).card = 2 by omega)
  have hcov := hx.cover s.hf
  rw [hp, Finset.sum_pair hne] at hcov
  rw [hp]
  unfold r
  by_cases h : (col A p ∩ fullAvoidLines q A i).card ≤
      (col A b ∩ fullAvoidLines q A i).card
  · exact ⟨b, by simp, by omega⟩
  · exact ⟨p, by simp, by omega⟩

/-- κ = J + 1 forces a full intersection with the larger partner. -/
private theorem full_hit (s : Setup q A δ) (hr : Rigid q A δ) (hi : u q A i = 1) :
    ∃ z ∈ row A i, z ∉ Y q A ∧
      (k q : ℤ) + δ - S q A + J q A i - R q A - 1 ≤ 2 * F q A z := by
  have hX : i ∈ X q A := mem_X.mpr (by omega)
  obtain ⟨x, hx⟩ := s.ho hX
  obtain ⟨p, hp, hrp⟩ := large_partner s hi hx
  have he := off_row hx.1 hp
  have hκ := hr.joined hi hx hp
  have hmiss := s.hf.kappa_add_card_missed he
  have hc := Finset.card_sdiff_add_card_inter (row A i) (missedPoints A p)
  have hn : ¬ row A i \ missedPoints A p ⊆ row A i ∩ Y q A := by
    intro hs
    have := Finset.card_le_card hs
    unfold J at hκ
    unfold rowDeg at hmiss
    omega
  obtain ⟨z, hz, hnz⟩ := Finset.not_subset.mp hn
  obtain ⟨hzi, hzm⟩ := Finset.mem_sdiff.mp hz
  have hY : z ∉ Y q A := fun h => hnz (Finset.mem_inter.mpr ⟨hzi,h⟩)
  refine ⟨z, hzi, hY, ?_⟩
  have hF := r_le_F s.hf he hzi (s.hb.v_eq_zero hY) hzm
  have hm := s.hf.card_fullAvoidLines s.hb i
  rw [hi, mul_one] at hm
  have hw : avoidLines A i ∩ X q A ⊆ (X q A).erase i := by
    intro j hj
    obtain ⟨ha, hd⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_erase.mpr ⟨(mem_avoidLines.mp ha).1.symm, hd⟩
  have hw' := Finset.card_le_card hw
  rw [Finset.card_erase_of_mem hX] at hw'
  have hR := Finset.card_pos.mpr (show (X q A).Nonempty from ⟨i, hX⟩)
  have hE := row_weight s hr hi
  unfold R
  omega

private theorem weight_indicator (hb : Bounded (k q) A) (z : Fin (n q)) :
    F q A z = ∑ M ∈ X q A, if M ∈ col A z then u q A M else 0 := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset (fun M h => (Finset.mem_filter.mp h).2)
  exact fun _ he hn => hb.u_eq_zero fun h => hn (Finset.mem_filter.mpr ⟨h, he⟩)

private theorem hit_cost (hr : Rigid q A δ)
    (hi : u q A i = 1) (hz : z ∈ row A i) (hY : z ∉ Y q A)
    {M : Fin (n q)} (hM : M ∈ X q A) (hm : M ∈ col A z) :
    u q A M ≤ 2 * (u q A M - 1) + (if M = i then 1 else 0) := by
  have hp := mem_X.mp hM
  split
  · next h => subst M; omega
  · next h =>
    have hne : u q A M ≠ 1 := fun hu =>
      hY (hr.separate hi hu h hz (mem_row.mpr (mem_col.mp hm)))
    omega

/-- The two distinguished unit lines cost one extra each and the unique
possible common line costs at most two extra. -/
private theorem two_hits (s : Setup q A δ) (hr : Rigid q A δ)
    (hi : u q A i = 1) (hj : u q A j = 1)
    (hz : z ∈ row A i) (hY : z ∉ Y q A)
    (hz' : z' ∈ row A j) (hY' : z' ∉ Y q A) (hne : z ≠ z') :
    F q A z + F q A z' ≤ 2 * ((δ : ℤ) - R q A) + 4 := by
  let B := col A z ∩ col A z'
  have hcost : ∀ M ∈ X q A,
      (if M ∈ col A z then u q A M else 0) + (if M ∈ col A z' then u q A M else 0) ≤
      2 * (u q A M - 1) + (if M = i then 1 else 0) + (if M = j then 1 else 0) +
      2 * (if M ∈ B then 1 else 0) := by
    intro M hM
    have hp := mem_X.mp hM
    have ha : (0 : ℤ) ≤ (if M = i then 1 else 0) := by split <;> omega
    have hb : (0 : ℤ) ≤ (if M = j then 1 else 0) := by split <;> omega
    by_cases hd : M ∈ col A z
    · have h := hit_cost hr hi hz hY hM hd
      by_cases hd' : M ∈ col A z'
      · have hB : M ∈ B := Finset.mem_inter.mpr ⟨hd, hd'⟩
        rw [ite_eq_left hd, ite_eq_left hd', ite_eq_left hB]
        omega
      · have hB : M ∉ B := fun h => hd' (Finset.mem_inter.mp h).2
        rw [ite_eq_left hd, ite_eq_right hd', ite_eq_right hB]
        omega
    · have hB : M ∉ B := fun h => hd (Finset.mem_inter.mp h).1
      rw [ite_eq_right hd, ite_eq_right hB]
      by_cases hd' : M ∈ col A z'
      · have h := hit_cost hr hj hz' hY' hM hd'
        rw [ite_eq_left hd']
        omega
      · rw [ite_eq_right hd']
        omega
  have hsum := Finset.sum_le_sum hcost
  have hB : ((X q A).filter fun M => M ∈ B).card ≤ 1 :=
    (Finset.card_le_card (show (X q A).filter (fun M => M ∈ B) ⊆ B from
      fun _ h => (Finset.mem_filter.mp h).2)).trans (free_iff_cols.mp s.hf z z' hne)
  have hXi : i ∈ X q A := mem_X.mpr (by omega)
  have hXj : j ∈ X q A := mem_X.mpr (by omega)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    s.hd.sum_X s.hb, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq', ite_eq_left hXi, ite_eq_left hXj, Finset.sum_boole] at hsum
  rw [weight_indicator s.hb, weight_indicator s.hb]
  unfold R
  omega

/-- Direct 15 §6.3. Two distinct full intersections force more deficit
than the total available on the lines. -/
theorem last_contradiction (s : Setup q A δ) (hr : Rigid q A δ) : False := by
  have hu := units_lower s
  obtain ⟨i, hui, j, huj, hij⟩ := Finset.one_lt_card.mp
    (show 1 < (units q A).card by omega)
  have hi := mem_units.mp hui
  have hj := mem_units.mp huj
  obtain ⟨z, hz, hy, hF⟩ := full_hit s hr hi
  obtain ⟨z', hz', hy', hF'⟩ := full_hit s hr hj
  have hne : z ≠ z' := by
    rintro rfl
    exact hy (hr.separate hi hj hij.symm hz hz')
  have hupp := two_hits s hr hi hj hz hy hz' hy' hne
  have hlow := hr.lower hi
  have hlow' := hr.lower hj
  have hR := s.hr
  have hδ := s.hδ
  omega

end Grid.LargeProof
