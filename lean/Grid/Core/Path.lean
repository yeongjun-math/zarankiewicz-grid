module

public import Grid.Core.Defect

@[expose] public section

namespace Grid

section
variable {I C : Type} [DecidableEq I] [DecidableEq C] (A : Inc I C)

/-- The ordered pair (y,z) traces the path i–z–y–p at an empty cell. -/
def Path (i : I) (p : C) (y : I) (z : C) : Prop :=
  (i, p) ∉ A ∧ y ≠ i ∧ z ≠ p ∧ (i, z) ∈ A ∧ (y, z) ∈ A ∧ (y, p) ∈ A

instance decPath (i : I) (p : C) (y : I) (z : C) : Decidable (Path A i p y z) := by
  unfold Path
  infer_instance

variable [Fintype I] [Fintype C]

def paths (i : I) (p : C) : Finset (I × C) :=
  Finset.univ.filter fun yz => Path A i p yz.1 yz.2

def kappa (i : I) (p : C) : ℕ := (paths A i p).card

def Z : Inc I C :=
  Finset.univ.filter fun x => x ∉ A ∧ kappa A x.1 x.2 = 0

end

def UnitBoth (q : ℕ) (A : Board (n q)) : Prop :=
  ∀ i p, (i, p) ∉ A → kappa A i p = 1 → ∀ y z, Path A i p y z →
    (u q A i = 1 → u q A y = 0) ∧ (v q A p = 1 → v q A z = 0)

end Grid
