module

public import Grid.Core.Basic
public import Mathlib.Algebra.Group.Int.Defs

@[expose] public section

namespace Grid

variable (q : ℕ) (A : Board (n q))

/-- Actual deficit. Use with a separate bound on both axes. -/
def Defect (δ : ℕ) : Prop := e A + δ = k q * n q

def u (i : Fin (n q)) : ℤ := (k q : ℤ) - (rowDeg A i : ℤ)
def v (p : Fin (n q)) : ℤ := (k q : ℤ) - (colDeg A p : ℤ)

def X : Finset (Fin (n q)) := Finset.univ.filter fun i => 0 < u q A i
def Y : Finset (Fin (n q)) := Finset.univ.filter fun p => 0 < v q A p
def R : ℕ := (X q A).card
def S : ℕ := (Y q A).card

def J (i : Fin (n q)) : ℕ := (row A i ∩ Y q A).card
def a (p : Fin (n q)) : ℕ := (col A p ∩ X q A).card
def E (i : Fin (n q)) : ℤ := ∑ p ∈ row A i, v q A p
def F (p : Fin (n q)) : ℤ := ∑ i ∈ col A p, u q A i

def Ordinary (i p : Fin (n q)) : Prop :=
  p ∈ row A i ∧ v q A p = 0 ∧ ∀ j ∈ X q A, j ≠ i → p ∉ row A j

def Drow : Prop :=
  ∀ i ∈ X q A, u q A i + (J q A i : ℤ) ≤ (S q A : ℤ)

/-- The numerical exception, relative to the given actual deficit. -/
def Exception (δ : ℕ) : Prop :=
  δ = k q - 3 ∧ ((R q A = 1 ∧ S q A = 1) ∨ (R q A = 2 ∧ S q A = 2))

end Grid
