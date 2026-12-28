module

public import Grid.Exception.Classification

/-! Direct 16 I §§1–3. The numerical exception uses the actual deficit.
No uniqueness of the violating row is asserted. -/

public section

namespace Grid

variable {q δ : ℕ} {A : Board (n q)}

/-- Start with any particular violating row. There is a split oriented
so that its first row is precisely that row. -/
theorem XShape_at (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hpos : 1 ≤ δ) (hub : δ ≤ k q - 3) (hrs : S q A ≤ R q A)
    {i : Fin (n q)} (hi : i ∈ X q A) (hbad : (S q A : ℤ) < u q A i + J q A i) :
    Exception q A δ ∧ ∃ s : SplitData q A, s.i = i := by
  have hk : δ + 3 ≤ k q := by omega
  have hr : 0 < R q A := Finset.card_pos.mpr ⟨i, hi⟩
  by_cases hR : R q A = 1
  · obtain ⟨he, hs, hw⟩ := Violation.one_row hq hf hb hd hpos hk hrs hi hbad hR
    exact ⟨⟨he, .inl ⟨hR, hs⟩⟩, hw⟩
  · obtain ⟨he, hr', hs, hw⟩ := Violation.many_rows hq hf hb hd hk hrs hi hbad (by omega)
    exact ⟨⟨he, .inr ⟨hr', hs⟩⟩, hw⟩

/-- A failure of the row condition forces both the numerical exception
and the split data used by the restoration theorem. -/
theorem XShape (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hpos : 1 ≤ δ) (hub : δ ≤ k q - 3) (hrs : S q A ≤ R q A) (h : ¬ Drow q A) :
    Exception q A δ ∧ Nonempty (SplitData q A) := by
  unfold Drow at h
  obtain ⟨i, hi⟩ := not_forall.mp h
  obtain ⟨hi, hbad⟩ := not_imp.mp hi
  obtain ⟨he, s, _⟩ := XShape_at hq hf hb hd hpos hub hrs hi (lt_of_not_ge hbad)
  exact ⟨he, ⟨s⟩⟩

/-- Sum the row inequalities over the positive support. -/
theorem Drow.defect_le (h : Drow q A) (hb : Bounded (k q) A) (hd : Defect q A δ) :
    δ ≤ R q A * S q A := by
  have hl := Finset.sum_le_card_nsmul (X q A) (u q A) (S q A : ℤ)
    (fun i hi => by have := h i hi; omega)
  rw [hd.sum_X hb, nsmul_eq_mul, ← Nat.cast_mul] at hl
  exact Int.ofNat_le.mp hl

theorem Exception.product_lt (he : Exception q A δ) (hq : 7 ≤ q) :
    R q A * S q A < δ := by
  rcases he with ⟨he, ⟨hr, hs⟩ | ⟨hr, hs⟩⟩ <;> rw [hr, hs, he, k] <;> omega

/-- The two adjacent equivalences are stated separately in a conjunction. -/
theorem Drow_iff (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hpos : 1 ≤ δ) (hub : δ ≤ k q - 3) (hrs : S q A ≤ R q A) :
    (Drow q A ↔ δ ≤ R q A * S q A) ∧ (δ ≤ R q A * S q A ↔ ¬ Exception q A δ) := by
  have h₁ : Drow q A → δ ≤ R q A * S q A := fun h => h.defect_le hb hd
  have h₂ : δ ≤ R q A * S q A → ¬ Exception q A δ :=
    fun h he => not_lt_of_ge h (he.product_lt hq)
  have h₃ : ¬ Exception q A δ → Drow q A := by
    intro hn
    by_contra h
    exact hn (XShape hq hf hb hd hpos hub hrs h).1
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩

theorem Drow_iff_not_exception (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hpos : 1 ≤ δ) (hub : δ ≤ k q - 3) (hrs : S q A ≤ R q A) :
    Drow q A ↔ ¬ Exception q A δ := by
  obtain ⟨h₁, h₂⟩ := Drow_iff hq hf hb hd hpos hub hrs
  exact h₁.trans h₂

end Grid
