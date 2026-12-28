module

public import Grid.Large.Basic

/-! Direct 15 §3.2, the case of exactly four full avoiding lines. -/

namespace Grid.LargeProof

open Finset

variable {q δ : ℕ} {A : Board (n q)} {i : Fin (n q)}

private theorem swap_hits {α : Type} [DecidableEq α] (s t : Finset α)
    (f g : α → Finset α) (h : ∀ x p, p ∈ f x ↔ x ∈ g p) :
    ∑ x ∈ s, (t ∩ f x).card = ∑ p ∈ t, (s ∩ g p).card := by
  simp only [← filter_mem_eq_inter, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => ?_
  simp only [h]

/-- Each of the four lines meets at most three candidates, and each candidate
lies on two lines. -/
private theorem six_candidates (hf : Free A) {L C : Finset (Fin (n q))}
    (hm : L.card = 4) (hc : ∀ p ∈ C, (col A p ∩ L).card = 2) : C.card ≤ 6 := by
  have hcount (l) (hl : l ∈ L) : (C ∩ row A l).card ≤ 3 := by
    have hs : C ∩ row A l ⊆ col (transpose A) l := by
      rw [col_transpose]
      exact inter_subset_right
    have h := hf.transpose.pencil_le (P := L.erase l) hs (notMem_erase _ _) (by
      intro p hp
      obtain ⟨hpC, hpl⟩ := mem_inter.mp hp
      have he := card_erase_of_mem
        (show l ∈ col A p ∩ L from mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hpl), hl⟩)
      rw [hc p hpC] at he
      obtain ⟨m, hm'⟩ := card_pos.mp (show 0 < ((col A p ∩ L).erase l).card by omega)
      obtain ⟨hne, hm'⟩ := mem_erase.mp hm'
      obtain ⟨hmp, hmL⟩ := mem_inter.mp hm'
      exact ⟨m, mem_erase.mpr ⟨hne, hmL⟩, by rwa [row_transpose]⟩)
    rwa [card_erase_of_mem hl, hm] at h
  have h := sum_le_sum hcount
  rw [swap_hits L C (row A) (col A) (fun _ _ => mem_row.trans mem_col.symm),
    sum_congr rfl (g := fun _ => 2) (fun p hp => (congrArg card (inter_comm L (col A p))).trans
      (hc p hp)), sum_const, sum_const, hm, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at h
  omega

/-- With four full avoiding lines there are too few candidate occurrences
to account for both missed points at each point of the unit line. -/
public theorem four_false (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hi : u q A i = 1)
    (hm : (fullAvoidLines q A i).card = 4) (ho : ∀ x ∈ row A i, Ordinary q A i x)
    (hc : ∀ ⦃x p⦄, x ∈ row A i → p ∈ missedPoints A x → r q A i p = 2 ∧
      (col A p ∩ avoidLines A i).card ≤ 3 ∧
      ((col A p ∩ avoidLines A i).card = 3 → ∀ ⦃z b⦄, z ∈ row A i →
        b ∈ missedPoints A z → b ≠ p → v q A b = 0)) : False := by
  let C := (row A i).biUnion (missedPoints A)
  let hits := fun p => ((row A i ∩ missedPoints A p).card : ℤ)
  have h6 := six_candidates hf (C := C) hm (by
    intro p hp
    obtain ⟨_, hx, hp⟩ := mem_biUnion.mp hp
    exact (hc hx hp).1)
  have hsum : ∑ p ∈ C, hits p = 2 * ((k q : ℤ) - 1) := by
    have he (x) (hx : x ∈ row A i) : (C ∩ missedPoints A x).card = 2 := by
      have hs : missedPoints A x ⊆ C := subset_biUnion_of_mem _ hx
      rw [inter_eq_right.mpr hs]
      have := (ho x hx).card_missedPoints hf hb
      omega
    have h := swap_hits (row A i) C (missedPoints A) (missedPoints A)
      (fun x p => by
        rw [mem_missedPoints, mem_missedPoints]
        exact ⟨NoJoin.symm, NoJoin.symm⟩)
    rw [sum_congr rfl he, sum_const, Nat.nsmul_eq_mul] at h
    unfold hits
    rw [← Nat.cast_sum, ← h, Nat.cast_mul, Nat.cast_ofNat]
    unfold u rowDeg at hi
    omega
  have h8 : 8 ≤ k q := by unfold k; omega
  have hhit (p) (hp : p ∈ C) :
      hits p ≤ 2 + v q A p ∧ (1 + v q A p < hits p → ∀ b ∈ C, b ≠ p → v q A b = 0) := by
    obtain ⟨x, hx, hp⟩ := mem_biUnion.mp hp
    obtain ⟨_, ha, hb'⟩ := hc hx hp
    have h := hf.avoid_through (off_row hx hp)
    unfold hits
    refine ⟨by omega, ?_⟩
    intro hgt b hbC hne
    obtain ⟨z, hz, hbz⟩ := mem_biUnion.mp hbC
    exact hb' (by omega) hz hbz hne
  by_cases h : ∃ b ∈ C, v q A b ≠ 0
  · obtain ⟨b, hbC, hne⟩ := h
    -- Any extra occurrence at another candidate would force b to be full.
    have hle (p) (hp : p ∈ C) : hits p ≤ 1 + v q A p + if p = b then 1 else 0 := by
      obtain ⟨hle, hg⟩ := hhit p hp
      split
      · omega
      · rename_i hpb
        have : ¬ 1 + v q A p < hits p := fun h => hne (hg h b hbC (Ne.symm hpb))
        omega
    have ht := sum_le_sum hle
    rw [hsum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at ht
    have ht' : ∑ p ∈ C, (if p = b then (1 : ℤ) else 0) = 1 := by simp [hbC]
    rw [ht'] at ht
    have := hd.sum_v_add_outside hb C
    omega
  · have hle (p) (hp : p ∈ C) : hits p ≤ 2 := by
      have hv : v q A p = 0 := Classical.byContradiction fun hn => h ⟨p, hp, hn⟩
      simpa [hv] using (hhit p hp).1
    have ht := sum_le_sum hle
    rw [hsum, sum_const, nsmul_eq_mul] at ht
    omega

end Grid.LargeProof
