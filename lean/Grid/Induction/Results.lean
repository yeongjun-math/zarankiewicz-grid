module

public import Grid.Induction.Completion

/-! Direct 16A in the bounded range. No choice of orientation appears
in the completion criterion. -/

public section

namespace Grid

variable {q δ : ℕ} {A B : Board (n q)}

/-- Each new mark in a row occupies a blank in an originally deficient column. -/
theorem Completes.drow (hc : Completes (k q) A B) : Drow q A := by
  intro i _
  have hr : row A i ⊆ row B i := fun _ h => mem_row.mpr (hc.1 (mem_row.mp h))
  have hs : row B i \ row A i ⊆ Y q A \ row A i := by
    intro p hp
    obtain ⟨hip, he⟩ := Finset.mem_sdiff.mp hp
    have hcol : col A p ⊂ col B p := by
      refine ⟨fun _ h => mem_col.mpr (hc.1 (mem_col.mp h)), fun h => he ?_⟩
      exact mem_row.mpr (mem_col.mp (h (mem_col.mpr (mem_row.mp hip))))
    have hlt : colDeg A p < colDeg B p := Finset.card_lt_card hcol
    rw [hc.2.2.2 p] at hlt
    exact Finset.mem_sdiff.mpr ⟨mem_Y.mpr (sub_pos.mpr (Int.ofNat_lt.mpr hlt)), he⟩
  have hrow : (row B i \ row A i).card + rowDeg A i = k q :=
    (Finset.card_sdiff_add_card_eq_card hr).trans (hc.2.2.1 i)
  have hcol : (Y q A \ row A i).card + J q A i = S q A := by
    rw [J, Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter _ _
  have := Finset.card_le_card hs
  unfold u
  omega

/-- Positive actual deficit guarantees a first insertion from the completion. -/
theorem Completes.not_saturated (hc : Completes (k q) A B) (hd : Defect q A δ)
    (hpos : 1 ≤ δ) : ¬ Saturated A := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (B \ A).card by rwa [hc.card_sdiff hd])
  obtain ⟨hxB, hxA⟩ := Finset.mem_sdiff.mp hx
  exact fun hs => hs x hxA (hc.2.1.mono (Finset.insert_subset hxB hc.1))

/-- The numerical criterion extends to zero deficit, independently of saturation. -/
theorem completes_iff_defect_le (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hub : δ ≤ k q - 3) :
    (∃ B, Completes (k q) A B) ↔ δ ≤ R q A * S q A := by
  constructor
  · rintro ⟨B, hc⟩
    exact hc.drow.defect_le hb hd
  · intro hle
    exact completes_of_not_exception hq hf hb hd hub fun he => (he.product_lt hq).not_ge hle

/-- Inserting into an exceptional board would lower its actual deficit
strictly below the exceptional value. The resulting completion is impossible. -/
theorem Exception.saturated (he : Exception q A δ) (hq : 7 ≤ q) (hf : Free A)
    (hb : Bounded (k q) A) (hd : Defect q A δ) : Saturated A := by
  by_contra hn
  have hk : 8 ≤ k q := Nat.succ_le_succ hq
  have hδ := he.1
  obtain ⟨D, hAD, hfD, hbD, hdD, _, _⟩ := Induction.insert_step hf hb hd (by omega) (by omega) hn
  have hne : ¬ Exception q D (δ - 1) := by
    intro h
    have := h.1
    omega
  obtain ⟨C, hc⟩ := completes_of_not_exception hq hfD hbD hdD (by omega) hne
  have hAC : Completes (k q) A C := ⟨hAD.trans hc.1, hc.2⟩
  exact (he.product_lt hq).not_ge (hAC.drow.defect_le hb hd)

/-- S07. The three adjacent equivalences of the bounded positive-deficit criterion. -/
theorem BCore (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hpos : 1 ≤ δ) (hub : δ ≤ k q - 3) :
    ((∃ B, Completes (k q) A B) ↔ ¬ Saturated A) ∧
    (¬ Saturated A ↔ δ ≤ R q A * S q A) ∧
    (δ ≤ R q A * S q A ↔ ¬ Exception q A δ) := by
  have hnum := completes_iff_defect_le hq hf hb hd hub
  have hs : ¬ Saturated A → ¬ Exception q A δ := fun hn he => hn (he.saturated hq hf hb hd)
  have hc := completes_of_not_exception hq hf hb hd hub
  have hn : (∃ B, Completes (k q) A B) → ¬ Saturated A := by
    rintro ⟨B, hB⟩
    exact hB.not_saturated hd hpos
  exact ⟨⟨hn, hc ∘ hs⟩, ⟨hnum.mp ∘ hc ∘ hs, hn ∘ hnum.mpr⟩,
    ⟨fun hle he => (he.product_lt hq).not_ge hle, hnum.mp ∘ hc⟩⟩

end Grid
