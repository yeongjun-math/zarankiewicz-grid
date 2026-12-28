module

public import Grid.Induction.Results

/-! The degree test, including the boundary and zero deficit. -/

public section

namespace Grid

theorem k_mul_n (q : ℕ) : k q * n q = P q + k q := by
  change k q * (N q + 1) = k q * N q + k q
  rw [Nat.mul_add, Nat.mul_one]

/-- Preserving all marks rules out a long row or column. -/
theorem Completes.bounded {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {b : ℕ} {A B : Inc I J} (hc : Completes b A B) : Bounded b A := by
  constructor
  · intro i
    rw [← hc.2.2.1 i]
    exact Finset.card_le_card (show row A i ⊆ row B i from
      fun _ h => mem_row.mpr (hc.1 (mem_row.mp h)))
  · intro p
    rw [← hc.2.2.2 p]
    exact Finset.card_le_card (show col A p ⊆ col B p from
      fun _ h => mem_col.mpr (hc.1 (mem_col.mp h)))

variable {q : ℕ} {A : Board (n q)}

/-- Obtain an actual deficit only after bounding the row sum. -/
theorem Bounded.exists_defect (hb : Bounded (k q) A) (he : P q + 3 ≤ e A) :
    ∃ δ, Defect q A δ ∧ δ ≤ k q - 3 := by
  have hle : e A ≤ k q * n q := by
    have h := Finset.sum_le_card_nsmul Finset.univ (rowDeg A) (k q) (fun i _ => hb.1 i)
    rwa [← rowSum, rowSum_eq_e, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
      Nat.mul_comm] at h
  obtain ⟨δ, hd⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨δ, hd.symm, ?_⟩
  rw [k_mul_n] at hd
  omega

/-- Existence alone, without invoking uniqueness or any long-axis estimate. -/
theorem completes_iff_degree (hq : 7 ≤ q) (hf : Free A) (he : P q + 3 ≤ e A) :
    (∃ B, Completes (k q) A B) ↔ Bounded (k q) A ∧ k q * n q ≤ e A + R q A * S q A := by
  by_cases hb : Bounded (k q) A
  · obtain ⟨δ, hd, hub⟩ := hb.exists_defect he
    rw [and_iff_right hb, ← hd, Nat.add_le_add_iff_left]
    rcases Nat.eq_zero_or_pos δ with hzero | hpos
    · subst δ
      exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨A, Finset.Subset.refl _, hf, hd.regular_of_zero hb⟩⟩
    obtain ⟨h₁, h₂, _⟩ := BCore hq hf hb hd hpos hub
    exact h₁.trans h₂
  · exact ⟨fun ⟨_, hc⟩ => (hb hc.bounded).elim, fun h => (hb h.1).elim⟩

/-- The degree criterion and the formula and uniqueness for any given completion. -/
theorem Criterion (hq : 7 ≤ q) (hf : Free A) (he : P q + 3 ≤ e A) :
    ((∃ B, Completes (k q) A B) ↔ Bounded (k q) A ∧ k q * n q ≤ e A + R q A * S q A) ∧
    ∀ B, Completes (k q) A B → B = A ∪ Z A ∧ ∀ C, Completes (k q) A C → C = B := by
  refine ⟨completes_iff_degree hq hf he, ?_⟩
  intro B hc
  obtain ⟨δ, hd, hub⟩ := hc.bounded.exists_defect he
  exact Forced hq hd (by omega) hc

/-- A bounded failure has the exceptional value as its actual deficit. -/
theorem Bounded.exception_of_failure (hb : Bounded (k q) A) (hq : 7 ≤ q) (hf : Free A)
    (he : P q + 3 ≤ e A) (hn : ¬ ∃ B, Completes (k q) A B) :
    Defect q A (k q - 3) ∧ Exception q A (k q - 3) := by
  obtain ⟨δ, hd, hub⟩ := hb.exists_defect he
  have hlt : R q A * S q A < δ := by
    apply Nat.lt_of_not_ge
    intro hle
    apply hn
    exact (completes_iff_degree hq hf he).mpr ⟨hb, hd ▸ Nat.add_le_add_left hle (e A)⟩
  have hx : Exception q A δ := by
    by_contra h
    exact hlt.not_ge ((BCore hq hf hb hd (by omega) hub).2.2.mpr h)
  exact hx.1 ▸ (show Defect q A δ ∧ Exception q A δ from ⟨hd, hx⟩)

/-- The equivalent support-size test in §1 of the reduced manuscript. -/
theorem completes_iff_max (hq : 7 ≤ q) (hf : Free A) (he : P q + 3 ≤ e A) :
    (∃ B, Completes (k q) A B) ↔ Bounded (k q) A ∧
      (e A = P q + 3 → 3 ≤ max (R q A) (S q A)) := by
  constructor
  · intro hc
    obtain ⟨hb, hle⟩ := (completes_iff_degree hq hf he).mp hc
    refine ⟨hb, fun h => ?_⟩
    by_contra hn
    have : R q A * S q A ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
    rw [k_mul_n, k] at hle
    omega
  · rintro ⟨hb, hmax⟩
    by_contra hn
    obtain ⟨hd, hx⟩ := hb.exception_of_failure hq hf he hn
    rw [Defect, k_mul_n, k] at hd
    have := hmax (by omega)
    rcases hx.2 with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> omega

theorem Criterion7 {A : Board 58} (hf : Free A) (he : 459 ≤ e A) :
    ((∃ B, Completes 8 A B) ↔ Bounded 8 A ∧ 464 ≤ e A + R 7 A * S 7 A) ∧
    ∀ B, Completes 8 A B → B = A ∪ Z A ∧ ∀ C, Completes 8 A C → C = B :=
  Criterion (q := 7) (by decide) hf he

theorem Criterion12 {A : Board 158} (hf : Free A) (he : 2044 ≤ e A) :
    ((∃ B, Completes 13 A B) ↔ Bounded 13 A ∧ 2054 ≤ e A + R 12 A * S 12 A) ∧
    ∀ B, Completes 13 A B → B = A ∪ Z A ∧ ∀ C, Completes 13 A C → C = B :=
  Criterion (q := 12) (by decide) hf he

end Grid
