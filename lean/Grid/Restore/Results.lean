module

public import Grid.Restore.Degrees
public import Grid.Restore.Free
public import Grid.Plane.Regular

/-! Direct 16 I §4. Restoration works for any split witness, including h = 0. -/

public section

namespace Grid

variable {q δ : ℕ} {A : Board (n q)}

/-- Recover a plane from an arbitrary split. No choice of a violating line is needed. -/
theorem XPlane (hq : 7 ≤ q) (hf : Free A) (s : SplitData q A) : HasPlane q :=
  hasPlane_of_regular_free s.card_line s.card_point (s.regular_merged hq hf) (s.free_merged hq hf)

/-- For the numerical exception, use the actual defect and the orientation of XShape. -/
theorem Exception.hasPlane (he : Exception q A δ) (hq : 7 ≤ q) (hf : Free A)
    (hb : Bounded (k q) A) (hd : Defect q A δ) (hpos : 1 ≤ δ) (hub : δ ≤ k q - 3)
    (hrs : S q A ≤ R q A) : HasPlane q := by
  have hn : ¬ Drow q A := fun h => (Drow_iff_not_exception hq hf hb hd hpos hub hrs).mp h he
  obtain ⟨s⟩ := (XShape hq hf hb hd hpos hub hrs hn).2
  exact XPlane hq hf s

end Grid
