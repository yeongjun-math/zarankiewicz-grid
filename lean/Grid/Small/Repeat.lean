module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Direct 14 §4.1. Lower bound for the number of marked mates in a pencil,
and incompatibility of the two counts of ordered pairs. -/

public section

namespace Grid.Small

/-- Outside M the sets L x are disjoint. Thus, after dropping all m marked
candidates, H disjoint sets of size at least k − 1 − d − m fit into k − m
places. This is (10), used without a division. -/
theorem repeated_lower {α β : Type} [DecidableEq β] {O : Finset α} {P M : Finset β}
    (L : α → Finset β) {k R S d : ℕ}
    (hb : R + S < k) (hd : d < S) (ho : 2 ≤ O.card) (ho' : k - R - S + d ≤ O.card)
    (hp : P.card = k) (hl : ∀ x ∈ O, L x ⊆ P)
    (hl' : ∀ x ∈ O, k - 1 - d ≤ (L x).card)
    (hm : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → L x ∩ L y ⊆ M) :
    (if R + S + 1 = k then R - 1 else R + 1) ≤ (P ∩ M).card := by
  let D := fun x => L x \ M
  have hD : (O : Set α).PairwiseDisjoint D := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hxz hyz
    obtain ⟨hlx, hn⟩ := Finset.mem_sdiff.mp hxz
    exact hn (hm x hx y hy hxy (Finset.mem_inter.mpr ⟨hlx, (Finset.mem_sdiff.mp hyz).1⟩))
  have hsub : O.biUnion D ⊆ P \ M := by
    intro z hz
    obtain ⟨x, hx, h⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hlx, hn⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨hl x hx hlx, hn⟩
  let t := k - 1 - d - (P ∩ M).card
  have hsize : ∀ x ∈ O, t ≤ (D x).card := by
    intro x hx
    have h := hl' x hx
    have hcard := Finset.card_sdiff_add_card_inter (L x) M
    have hi := Finset.card_le_card (Finset.inter_subset_inter (hl x hx) (Finset.Subset.refl M))
    unfold D t
    omega
  have htotal : (O.card - 1) * t + t ≤ (P \ M).card := by
    calc
      _ = O.card * t := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ O.card by omega)]
      _ = ∑ _x ∈ O, t := by rw [Finset.sum_const]; rfl
      _ ≤ ∑ x ∈ O, (D x).card := Finset.sum_le_sum hsize
      _ ≤ _ := by rw [← Finset.card_biUnion hD]; exact Finset.card_le_card hsub
  have ht : t = k - 1 - d - (P ∩ M).card := rfl
  have hcard := Finset.card_sdiff_add_card_inter P M
  split
  · by_contra hn
    have := Nat.mul_le_mul_left (O.card - 1) (show 3 ≤ t by omega)
    omega
  · by_contra hn
    have := Nat.mul_le_mul_left (O.card - 1) (show 2 ≤ t by omega)
    omega

/-- The ordered pairs of deficient lines bound b from above, while the
ordered pairs of marked lines force it strictly above that bound. -/
theorem size_contradiction {k R S b : ℕ} (hk : 8 ≤ k) (hs : S ≤ R)
    (hpos : 0 < b) (hu : b * 2 * (2 - 1) ≤ R * (R - 1))
    (hl : let m := if R + S + 1 = k then R - 1 else R + 1
          b * m * (m - 1) ≤ b * (b - 1)) : False := by
  let m := if R + S + 1 = k then R - 1 else R + 1
  have hm : m * (m - 1) ≤ b - 1 :=
    Nat.le_of_mul_le_mul_left ((Nat.mul_assoc b m (m - 1)).symm.le.trans hl) hpos
  have h1 : R ≤ (m - 1) * 2 := by unfold m; split <;> omega
  have h2 : R - 1 ≤ m := by unfold m; split <;> omega
  have h := Nat.mul_le_mul h1 h2
  rw [Nat.mul_comm _ m, ← Nat.mul_assoc] at h
  omega

end Grid.Small
