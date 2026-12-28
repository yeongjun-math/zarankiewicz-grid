module

public import Grid.Main.Criterion

/-! Yan, Definition 1.1 and Conjecture 9.3, in orders at least seven. -/

namespace Grid

/-- No blank admits a single mark preserving both freeness and the degree cap.
Freeness and the cap on the initial board are separate hypotheses. -/
@[expose] public def CapTerminal {m : ℕ} (b : ℕ) (A : Board m) : Prop :=
  ∀ x, x ∉ A → ¬ (Free (insert x A) ∧ Bounded b (insert x A))

public section

variable {q δ : ℕ}

/-- At positive deficit below the boundary, any new mark of a regular
completion gives a legal single insertion on the original labels. -/
theorem exists_capped_insert {A : Board (n q)} (hq : 7 ≤ q) (hf : Free A)
    (hb : Bounded (k q) A) (hd : Defect q A δ) (hpos : 1 ≤ δ) (hub : δ ≤ q - 3) :
    ∃ x ∉ A, Free (insert x A) ∧ Bounded (k q) (insert x A) := by
  have he : P q + 4 ≤ e A := by
    rw [Defect, k_mul_n, k] at hd
    omega
  obtain ⟨B, hc⟩ := (completes_iff_max hq hf (by omega : P q + 3 ≤ e A)).mpr
    ⟨hb, fun h => by omega⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (B \ A).card by rwa [hc.card_sdiff hd])
  obtain ⟨hxB, hxA⟩ := Finset.mem_sdiff.mp hx
  have hc' : Completes (k q) (insert x A) B := ⟨Finset.insert_subset hxB hc.1, hc.2⟩
  exact ⟨x, hxA, hc.2.1.mono hc'.1, hc'.bounded⟩

/-- Yan's B(q) for q ≥ 7. Clearing the denominator preserves the strict lower bound. -/
theorem Yan93 (hq : 7 ≤ q) (hlo : q - 1 < 3 * δ) (hub : δ ≤ q - 3) :
    ¬ ∃ A : Board (n q), Free A ∧ Bounded (k q) A ∧ Defect q A δ ∧ CapTerminal (k q) A := by
  rintro ⟨A, hf, hb, hd, ht⟩
  obtain ⟨x, hx, h⟩ := exists_capped_insert hq hf hb hd (by omega) hub
  exact ht x hx h

end
end Grid
