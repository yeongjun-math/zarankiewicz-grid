module

public import Grid.Davies.Specialize
import PlaneCompletion.AffineShape

/-!
Connect Jason Davies's *Completing rectangle-free arrays to projective planes*,
Theorems 1 and 2, to the fixed-order propositions in `Grid.Core.Basic`.
The incidence matrix and the integer casts stay private to this module.
-/

namespace Grid.Davies
open Finset

variable {m n : ℕ}

private def matrix (A : Inc (Fin m) (Fin n)) (i : Fin m) (p : Fin n) : ℤ :=
  if (i, p) ∈ A then 1 else 0

private theorem matrix_free {A : Inc (Fin m) (Fin n)} (hA : Free A) :
    PlaneCompletion.Free (matrix A) where
  bit i p := by
    by_cases h : (i, p) ∈ A <;> simp [matrix, h]
  rect := by
    intro i j p r hij a b c d
    simp [matrix, ite_eq_left_iff] at a b c d
    exact card_le_one.mp (hA i j hij) p (by simp [row, a, b]) r (by simp [row, c, d])

private theorem mass_matrix (A : Inc (Fin m) (Fin n)) :
    PlaneCompletion.mass (matrix A) univ univ = (A.card : ℤ) := by
  unfold PlaneCompletion.mass PlaneCompletion.deg
  rw [← Fintype.sum_prod_type' (matrix A)]
  simp [matrix]

private theorem width (q : ℕ) : (N q : ℤ) = PlaneCompletion.planeSize q := by
  simp [N, PlaneCompletion.planeSize]

/-- Davies, Theorem 1, with all `N q` columns and at most `q²` rows. -/
public theorem dv1 {q : ℕ} (hq : 7 ≤ q) : DV1 q := by
  apply dv1_of_upper
  intro m _ hm A hA
  have h := PlaneCompletion.Recovery.oneSidedUpper (q := (q : ℤ)) (m := (m : ℤ))
    (by omega) (by rw [← width]; omega) (matrix A) univ univ (matrix_free hA)
    (by simp) (by simpa using width q)
  rw [mass_matrix] at h
  exact_mod_cast h

/-- Theorem 2 contributes only the forward implication for the order.
No existence or nonexistence assumption about a plane is required. -/
public theorem dv2minus {q : ℕ} (hq : 7 ≤ q) : DV2minus q := by
  apply dv2minus_of_equality hq (dv1 hq)
  intro m hlo hhi A hA he
  have h := PlaneCompletion.Recovery.affineEquality (q := (q : ℤ)) (m := (m : ℤ))
    (A := univ) (B := univ) (by omega) (by omega) (by exact_mod_cast hhi)
    (matrix_free hA) (by simp) (by simpa using width q) (by rw [mass_matrix, he]; simp)
  apply Int.ofNat_inj.mp
  rw [Int.natCast_pow, Int.natCast_sub (by omega : m ≤ q ^ 2 + 1),
    Int.natCast_add, Int.natCast_pow, Int.natCast_one]
  exact h.1

end Grid.Davies
