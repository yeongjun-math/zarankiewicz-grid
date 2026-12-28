module

public import Grid.Local.Intersection

/-! Counts for the chosen deficient row of direct 16, Part I. -/

@[expose] public section

namespace Grid.Violation

variable (q : ℕ) (A : Board (n q)) (x N : Fin (n q))

/-- Number of clean lines through x. -/
def K : ℕ := (col A x ∩ cleanLines q A).card

/-- Every clean line through x avoids N. -/
def Avoids : Prop := col A x ∩ cleanLines q A ⊆ avoidLines A N

/-- Full points of the line N. -/
def fullRow : Finset (Fin (n q)) := row A N \ Y q A

/-- Indicator of an intersection at a full point, used only for distinct lines. -/
def eta (i j : Fin (n q)) : ℕ := (fullRow q A i ∩ fullRow q A j).card

end Grid.Violation
