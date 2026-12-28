module

public import Grid.Local.Intersection

/-! Direct 15 §3.1. Summing (A8) over the fibres of an assignment. -/

namespace Grid.LargeProof

open Finset

/-- D omits at most the point carrying more than half of the total weight.
If such a point was removed, the remaining weight is smaller than the number
of available deficient lines. -/
private theorem ordinary_sum {α : Type} [DecidableEq α] {J : ℤ} {D O : Finset α}
    {b u : α → ℤ} (hJ : 3 ≤ J) (hd : (D.card : ℤ) = J ∨ (D.card : ℤ) = J - 1)
    (hb : ∀ x ∈ D, 0 ≤ b x) (hB : (∑ x ∈ D, b x) + 3 ≤ J)
    (hs : (D.card : ℤ) = J - 1 → (∑ x ∈ D, b x) < (O.card : ℤ))
    (hu : ∀ y ∈ O, 1 ≤ u y) (hU : (∑ y ∈ O, u y) + 3 ≤ J)
    (f : α → α) (hf : ∀ x ∈ D, f x ∈ O)
    (ha : ∀ y ∈ O, ∀ T : Finset α, T ⊆ D → (∀ x ∈ T, f x = y) →
      u y < (T.card : ℤ) →
      ((T.card : ℤ) - u y) * (J + 2) ≤ (∑ x ∈ T, b x) + 2 * T.card + 2) : False := by
  let T := fun y => D.filter fun x => f x = y
  let j := fun y => ((T y).card : ℤ)
  let B := fun y => ∑ x ∈ T y, b x
  let h := fun y => max 0 (j y - u y)
  have hj : ∑ y ∈ O, j y = (D.card : ℤ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      sum_fiberwise_of_maps_to hf (fun _ => (1 : ℤ))
  have hsum : ∑ y ∈ O, B y = ∑ x ∈ D, b x := sum_fiberwise_of_maps_to hf b
  have hdef : (D.card : ℤ) ≤ (∑ y ∈ O, u y) + ∑ y ∈ O, h y := by
    rw [← hj, ← sum_add_distrib]
    apply sum_le_sum
    intro y _
    have : j y - u y ≤ h y := le_max_right _ _
    omega
  -- On a fibre with positive excess, absorb the constant 2 into 2h.
  -- The second bound also accounts for each unused unit of capacity.
  have bounds (y) (hy : y ∈ O) :
      h y * J ≤ B y + 2 * j y ∧
      h y * J ≤ B y + 2 * (u y - 1) + 4 * h y := by
    have ht : T y ⊆ D := filter_subset _ _
    by_cases hp : u y < j y
    · have he : h y = j y - u y := max_eq_right (sub_nonneg.mpr hp.le)
      have ha' := ha y hy (T y) ht (fun _ hx => (mem_filter.mp hx).2) hp
      change (j y - u y) * (J + 2) ≤ B y + 2 * j y + 2 at ha'
      rw [← he, mul_add] at ha'
      omega
    · have he : h y = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt hp))
      have hby : 0 ≤ B y := sum_nonneg fun x hx => hb x (ht hx)
      have hjy : 0 ≤ j y := Nat.cast_nonneg _
      have := hu y hy
      rw [he, zero_mul]
      omega
  have hfirst := sum_le_sum (s := O) fun y hy => (bounds y hy).1
  rw [← sum_mul, sum_add_distrib, hsum, ← mul_sum, hj] at hfirst
  have hsmall : (∑ y ∈ O, h y) < 3 := by
    by_contra hlarge
    have := mul_le_mul_of_nonneg_right (le_of_not_gt hlarge) (show 0 ≤ J by omega)
    omega
  have htwo : (∑ y ∈ O, h y) = 2 := by omega
  have hleft := hs (by omega)
  have hsecond := sum_le_sum (s := O) fun y hy => (bounds y hy).2
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, hsum, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hsecond
  rw [htwo] at hfirst hsecond
  omega

/-- Remove a point with more than half of the weight, if present. Assign
the remaining points to lines whose fibers satisfy (A8). -/
public theorem ordinary_assignment {α : Type} [DecidableEq α] {J : ℤ} {P O : Finset α}
    {b u : α → ℤ} (hJ : 3 ≤ J) (hp : (P.card : ℤ) = J)
    (hb : ∀ x ∈ P, 0 ≤ b x) (hB : (∑ x ∈ P, b x) + 3 ≤ J)
    (hs : ∀ x ∈ P, b x ≤ (O.card : ℤ))
    (hu : ∀ y ∈ O, 1 ≤ u y) (hU : (∑ y ∈ O, u y) + 3 ≤ J)
    (pred : α → α → Prop)
    (hf : ∀ x ∈ P, 2 * b x ≤ ∑ z ∈ P, b z → ∃ y ∈ O, pred x y)
    (ha : ∀ y ∈ O, ∀ T : Finset α, T ⊆ P → (∀ x ∈ T, pred x y) →
      u y < (T.card : ℤ) →
      ((T.card : ℤ) - u y) * (J + 2) ≤ (∑ x ∈ T, b x) + 2 * T.card + 2) : False := by
  have hex : ∃ D ⊆ P, ((D.card : ℤ) = J ∨ (D.card : ℤ) = J - 1) ∧
      ((D.card : ℤ) = J - 1 → (∑ x ∈ D, b x) < (O.card : ℤ)) ∧
      ∀ x ∈ D, 2 * b x ≤ ∑ z ∈ P, b z := by
    by_cases he : ∃ s ∈ P, (∑ z ∈ P, b z) < 2 * b s
    · obtain ⟨s, hsP, hheavy⟩ := he
      have hc := card_erase_of_mem hsP
      have hsum := sum_erase_add P b hsP
      have := hs s hsP
      refine ⟨P.erase s, erase_subset _ _, Or.inr (by omega), fun _ => by omega, ?_⟩
      intro x hx
      have hbx := single_le_sum (f := b) (fun z hz => hb z (mem_erase.mp hz).2) hx
      omega
    · exact ⟨P, Subset.refl _, Or.inl hp, fun _ => by omega,
        fun x hx => le_of_not_gt fun h => he ⟨x, hx, h⟩⟩
  obtain ⟨D, hDP, hd, hrest, hlight⟩ := hex
  have hchoose (x : α) : ∃ y, x ∈ D → y ∈ O ∧ pred x y := by
    by_cases hx : x ∈ D
    · obtain ⟨y, hy, hxy⟩ := hf x (hDP hx) (hlight x hx)
      exact ⟨y, fun _ => ⟨hy, hxy⟩⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  obtain ⟨f, hmap⟩ := Classical.axiomOfChoice hchoose
  have := sum_le_sum_of_subset_of_nonneg hDP (fun x hx _ => hb x hx)
  apply ordinary_sum hJ hd (fun x hx => hb x (hDP hx)) (by omega) hrest hu hU
    f (fun x hx => (hmap x hx).1)
  intro y hy T ht hT
  exact ha y hy T (ht.trans hDP) fun x hx => (hT x hx) ▸ (hmap x (ht hx)).2

end Grid.LargeProof
