module

public import Grid.Core.Defect

@[expose] public section

namespace Grid

section
variable {I C : Type} [DecidableEq I] [DecidableEq C] (A : Inc I C)

def NoJoin (x y : C) : Prop :=
  x ≠ y ∧ ∀ l : I, (l, x) ∈ A → (l, y) ∉ A

/-- Outside the two named lines through x, all lines through x meet U,
and every point of U occurs on one of those lines. -/
def Connects (x : C) (l₁ l₂ : I) (U : Finset C) : Prop :=
  (∀ l, (l, x) ∈ A → l ≠ l₁ → l ≠ l₂ → ∃ c ∈ U, (l, c) ∈ A) ∧
  (∀ c ∈ U, ∃ l, l ≠ l₁ ∧ l ≠ l₂ ∧ (l, x) ∈ A ∧ (l, c) ∈ A)

end

/-- Witnesses at the start of direct-16 I §4, before the outside-point count.
S25 produces Nonempty (SplitData q A). S28 may unpack a witness. -/
structure SplitData (q : ℕ) (A : Board (n q)) where
  t : ℕ
  h : ℕ
  t_pos : 0 < t
  total : t + h = k q - 3
  i : Fin (n q)
  N : Fin (n q)
  T : Fin (n q)
  r : Fin (n q)
  p : Fin (n q)
  q' : Fin (n q)
  A' : Finset (Fin (n q))
  C' : Finset (Fin (n q))
  Z' : Finset (Fin (n q))
  lines : i ≠ N ∧ i ≠ T ∧ N ≠ T
  points : r ≠ p ∧ r ≠ q' ∧ p ≠ q'
  separate : Disjoint ({r, p, q'} : Finset _) (A' ∪ C' ∪ Z')
  parts : Disjoint A' C' ∧ Disjoint A' Z' ∧ Disjoint C' Z'
  row_i : row A i = {r, p} ∪ A'
  row_N : row A N = {r, q'} ∪ C'
  row_T : row A T = {p, q'} ∪ Z'
  size_A : A'.card = h + 1
  size_C : C'.card = t + 1
  size_Z : Z'.card = k q - 2
  u_i : u q A i = (t : ℤ)
  u_N : u q A N = (h : ℤ)
  u_other : ∀ l, l ≠ i → l ≠ N → u q A l = 0
  v_p : v q A p = (h : ℤ)
  v_q' : v q A q' = (t : ℤ)
  v_other : ∀ x, x ≠ p → x ≠ q' → v q A x = 0
  apart_AC : ∀ x ∈ A', ∀ y ∈ C', NoJoin A x y
  apart_rZ : ∀ z ∈ Z', NoJoin A r z
  through_p : Connects A p i T C'
  through_q' : Connects A q' N T A'

end Grid
