module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Nat.Defs

@[expose] public section

namespace Grid

abbrev Inc (R C : Type) := Finset (R × C)
abbrev Board (m : ℕ) := Inc (Fin m) (Fin m)

def k (q : ℕ) := q + 1
def N (q : ℕ) := q ^ 2 + q + 1
def n (q : ℕ) := N q + 1
def P (q : ℕ) := k q * N q

instance neZeroN (q : ℕ) : NeZero (N q) := ⟨Nat.succ_ne_zero _⟩
instance neZeroBoardSize (q : ℕ) : NeZero (n q) := ⟨Nat.succ_ne_zero _⟩

section
variable {R C R' C' : Type}

def e (A : Inc R C) : ℕ := A.card

def transpose (A : Inc R C) : Inc C R :=
  A.map (Equiv.prodComm R C).toEmbedding

def reindex (f : R ≃ R') (g : C ≃ C') (A : Inc R C) : Inc R' C' :=
  A.map (Equiv.prodCongr f g).toEmbedding

variable [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def row (A : Inc R C) (i : R) : Finset C :=
  Finset.univ.filter (fun p => (i, p) ∈ A)

def col (A : Inc R C) (p : C) : Finset R :=
  Finset.univ.filter (fun i => (i, p) ∈ A)

def rowDeg (A : Inc R C) (i : R) : ℕ := (row A i).card
def colDeg (A : Inc R C) (p : C) : ℕ := (col A p).card
def rowSum (A : Inc R C) : ℕ := ∑ i, rowDeg A i
def colSum (A : Inc R C) : ℕ := ∑ p, colDeg A p

def Free (A : Inc R C) : Prop :=
  ∀ i j : R, i ≠ j → (row A i ∩ row A j).card ≤ 1

def Regular (b : ℕ) (A : Inc R C) : Prop :=
  (∀ i, rowDeg A i = b) ∧ (∀ p, colDeg A p = b)

def Bounded (b : ℕ) (A : Inc R C) : Prop :=
  (∀ i, rowDeg A i ≤ b) ∧ (∀ p, colDeg A p ≤ b)

def Completes (b : ℕ) (A B : Inc R C) : Prop :=
  A ⊆ B ∧ Free B ∧ Regular b B

/-- Insertion test only. Freeness of the input is a separate hypothesis. -/
def Saturated (A : Inc R C) : Prop :=
  ∀ x, x ∉ A → ¬ Free (insert x A)

end

def Plane (q : ℕ) (A : Board (N q)) : Prop :=
  Regular (k q) A ∧
  (∀ i j, i ≠ j → (row A i ∩ row A j).card = 1) ∧
  (∀ p r, p ≠ r → (col A p ∩ col A r).card = 1)

def HasPlane (q : ℕ) : Prop := ∃ A, Plane q A

def HasReg (q : ℕ) : Prop :=
  ∃ A : Board (n q), Free A ∧ Regular (k q) A

def Good (q d : ℕ) : Prop :=
  ∀ A : Board (n q), Free A → k q * n q ≤ A.card + d →
    ∃ B, Completes (k q) A B

def Exact (q d : ℕ) : Prop := Good q d ∧ ¬ Good q (d + 1)

def ZLe (m a : ℕ) : Prop := ∀ A : Board m, Free A → A.card ≤ a

/-- Fixed-order input for S03. The caller supplies q ≥ 7 when proving it. -/
def DV1 (q : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ q ^ 2 →
    ∀ A : Inc (Fin m) (Fin (N q)), Free A → A.card ≤ q * m + q ^ 2 + 1

def DV2minus (q : ℕ) : Prop :=
  ∀ A : Inc (Fin (q ^ 2 - 1)) (Fin (N q)), Free A → A.card ≤ k q * q ^ 2 - q

end Grid
