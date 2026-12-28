module

public import Grid.Classes.LongRestore
public import Grid.Classes.Endpoints

/-! Theorem 5.8, Appendix B. The predicates describe constructions up to
arbitrary independent bijections and transposition. No hypothesis of
noncompletion, existence of a plane, or an a priori degree bound is needed. -/

public section
namespace Grid
open Classes

variable {q : ℕ} {A : Board (n q)}

/-- The three construction predicates on a boundary board, read off from
completability and the two-axis degree bound. -/
theorem Class3_cases (hq : 7 ≤ q) (hf : Free A) (he : e A = P q + 3) :
    (RegularType q A ↔ ∃! B, Completes (k q) A B) ∧
    (LongType q A ↔ ¬ Bounded (k q) A) ∧
    (ModifiedType q A ↔ Bounded (k q) A ∧ ¬ ∃ B, Completes (k q) A B) :=
  ⟨⟨fun h => (h.result hq).2.2,fun h =>
      (RegularType.iff_completion hq).mpr ⟨he,h.exists⟩⟩,
   ⟨fun h => (h.result hq).2.2.2, LongType.of_unbounded hq hf he⟩,
   ⟨fun h => (h.result hq).2.2,fun h => ModifiedType.of_failure hq hf he h.1 h.2⟩⟩

/-- Exactly one construction type occurs. Uniqueness concerns the type,
not the numbering or the choice of plane coordinates. -/
theorem Class3 (hq : 7 ≤ q) (hf : Free A) (he : e A = P q + 3) :
    (RegularType q A ∨ LongType q A ∨ ModifiedType q A) ∧
    ¬ (RegularType q A ∧ LongType q A) ∧
    ¬ (RegularType q A ∧ ModifiedType q A) ∧
    ¬ (LongType q A ∧ ModifiedType q A) := by
  refine ⟨?_,exclusive hq A⟩
  by_cases hc : ∃ B, Completes (k q) A B
  · exact .inl ((RegularType.iff_completion hq).mpr ⟨he,hc⟩)
  by_cases hb : Bounded (k q) A
  · exact .inr (.inr (ModifiedType.of_failure hq hf he hb hc))
  · exact .inr (.inl (LongType.of_unbounded hq hf he hb))

/-- Both directions, including freeness and the exact size for every model. -/
theorem Class3_iff (hq : 7 ≤ q) :
    Free A ∧ e A = P q + 3 ↔ RegularType q A ∨ LongType q A ∨ ModifiedType q A :=
  ⟨fun h => (Class3 hq h.1 h.2).1,sound hq⟩

end Grid
