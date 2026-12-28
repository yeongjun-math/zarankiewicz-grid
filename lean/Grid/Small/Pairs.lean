module

public import Grid.Local.Intersection

/-! Ordered pairs of distinct lines, counted at their points of intersection. -/

public section

namespace Grid.Small

/-- Direct 14 §4.1. A pair of lines through a marked point cannot be counted
at any other point. The sets of lines and points can be chosen independently. -/
theorem pair_bound_col {q : ℕ} {A : Board (n q)} (hf : Free A)
    {L P : Finset (Fin (n q))} {m : ℕ} (hdeg : ∀ p ∈ P, m ≤ (col A p ∩ L).card) :
    P.card * m * (m - 1) ≤ L.card * (L.card - 1) := by
  let pairs := fun p => (col A p ∩ L).offDiag
  have hd : (P : Set _).PairwiseDisjoint pairs := by
    intro p _ r _ hpr
    apply Finset.disjoint_left.mpr
    intro ij hp hr
    obtain ⟨hip, hjp, hne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hir, hjr, _⟩ := Finset.mem_offDiag.mp hr
    exact hpr (hf.col_eq hne
      (mem_col.mp (Finset.mem_inter.mp hip).1) (mem_col.mp (Finset.mem_inter.mp hjp).1)
      (mem_col.mp (Finset.mem_inter.mp hir).1) (mem_col.mp (Finset.mem_inter.mp hjr).1))
  have hs : P.biUnion pairs ⊆ L.offDiag := by
    intro ij hij
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hij
    exact Finset.offDiag_mono (Finset.inter_subset_right (s₁ := col A p) (s₂ := L)) hp
  have count (s : Finset (Fin (n q))) : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc
    P.card * m * (m - 1) = ∑ _p ∈ P, m * (m - 1) := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ p ∈ P, (pairs p).card := by
      apply Finset.sum_le_sum
      intro p hp
      unfold pairs
      rw [count]
      exact Nat.mul_le_mul (hdeg p hp) (Nat.sub_le_sub_right (hdeg p hp) _)
    _ = (P.biUnion pairs).card := (Finset.card_biUnion hd).symm
    _ ≤ L.offDiag.card := Finset.card_le_card hs
    _ = L.card * (L.card - 1) := count L

end Grid.Small
