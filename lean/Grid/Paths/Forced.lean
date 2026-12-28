module

public import Grid.Paths.Exchange
public import Grid.Paths.Regular

/-! Surviving paths and the uniquely forced regular completion. -/

public section

namespace Grid

variable {q δ : ℕ} {A B : Board (n q)} {i p : Fin (n q)}

/-- The actual deficit counts the marks added by any completion. -/
theorem Completes.card_sdiff (hc : Completes (k q) A B) (hd : Defect q A δ) :
    (B \ A).card = δ := by
  have h := hc.2.2.e_eq
  rw [Fintype.card_fin] at h
  have hsum : (B \ A).card + e A = k q * n q :=
    (Finset.card_sdiff_add_card_eq_card hc.1).trans h
  exact Nat.add_left_cancel ((Nat.add_comm _ _).trans (hsum.trans hd.symm))

/-- Deleting δ marks destroys at most δ of the paths at a fixed original blank. -/
theorem Completes.kappa_lower (hc : Completes (k q) A B) (hd : Defect q A δ)
    (he : (i, p) ∉ B) : k q - 1 ≤ kappa A i p + δ := by
  have h := kappa_le_add_card_sdiff hc.1 hc.2.1 he
  rw [hc.card_sdiff hd] at h
  exact (Paths hc.2.1 hc.2.2 he).1.trans h

theorem Completes.kappa_pos (hc : Completes (k q) A B) (hq : 1 ≤ q)
    (hd : Defect q A δ) (hδ : δ ≤ k q - 2) (he : (i, p) ∉ B) :
    0 < kappa A i p := by
  have h := hc.kappa_lower hd he
  have hk : 2 ≤ k q := Nat.succ_le_succ hq
  omega

/-- The added marks are exactly the initially insertable blanks, including when δ = 0. -/
theorem Completes.sdiff_eq_Z (hc : Completes (k q) A B) (hq : 1 ≤ q)
    (hd : Defect q A δ) (hδ : δ ≤ k q - 2) : B \ A = Z A := by
  apply Finset.ext
  rintro ⟨i, p⟩
  rw [Finset.mem_sdiff, mem_Z]
  constructor
  · rintro ⟨hb, ha⟩
    refine ⟨ha, kappa_eq_zero_iff.mpr ?_⟩
    exact fun _ _ hp => hp.notMem_of_free hc.1 hc.2.1 hb
  · rintro ⟨ha, hz⟩
    refine ⟨?_, ha⟩
    by_contra he
    exact (Nat.ne_of_gt (hc.kappa_pos hq hd hδ he)) hz

theorem Completes.eq_union_Z (hc : Completes (k q) A B) (hq : 1 ≤ q)
    (hd : Defect q A δ) (hδ : δ ≤ k q - 2) : B = A ∪ Z A := by
  rw [← hc.sdiff_eq_Z hq hd hδ, Finset.union_sdiff_of_subset hc.1]

/-- A given completion is forced, with both its formula and uniqueness (S01). -/
theorem Forced (hq : 7 ≤ q) (hd : Defect q A δ) (hδ : δ ≤ k q - 2)
    (hc : Completes (k q) A B) :
    B = A ∪ Z A ∧ ∀ C, Completes (k q) A C → C = B := by
  have hq' : 1 ≤ q := by omega
  have hB := hc.eq_union_Z hq' hd hδ
  exact ⟨hB, fun _ hC => (hC.eq_union_Z hq' hd hδ).trans hB.symm⟩

/-- A blank with a single path already rules out a completion at this deficit (S07).
The path keeps the blank empty, so the upper bound applies in the final array. -/
theorem not_completes_of_kappa_eq_one (hq : 7 ≤ q) (hd : Defect q A δ)
    (hδ : δ ≤ k q - 3) (hone : kappa A i p = 1) : ¬ Completes (k q) A B := by
  intro hc
  have hpos : 0 < kappa A i p := Nat.zero_lt_one.trans_eq hone.symm
  obtain ⟨y, z, hp⟩ := kappa_pos_iff.mp hpos
  have he := hp.notMem_of_free hc.1 hc.2.1
  have hu := kappa_le_one_add hc.1 hc.2.1 he hone (le_of_eq (hc.card_sdiff hd))
  have hl := (Paths hc.2.1 hc.2.2 he).1
  have hk : 8 ≤ k q := Nat.succ_le_succ hq
  omega

end Grid
