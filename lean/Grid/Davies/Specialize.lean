module

public import Grid.Core.Basic

/-!
Numerical part of Appendix A. The two inputs below are the upper bound of
Davies, Theorem 1, and just the necessary order condition of Theorem 2.
The external proofs are supplied in `Grid.Davies.Bridge`.
-/

public section
namespace Grid.Davies

/-- On the small side of the maximum, the threshold is `q*m + q² + 1`. -/
theorem dv1_of_upper {q : ℕ}
    (upper : ∀ m : ℕ, 1 ≤ m → m ≤ N q →
      ∀ A : Inc (Fin m) (Fin (N q)), Free A →
        A.card ≤ q * m + max m (q ^ 2 + 1)) : DV1 q := by
  intro m hlo hhi A hA
  have h := upper m hlo (by unfold N; omega) A hA
  rwa [max_eq_right (by omega : m ≤ q ^ 2 + 1), ← Nat.add_assoc] at h

/-- Deleting one of the `q²` rows puts us strictly inside Theorem 2's range.
Equality would force order four. The remaining strict bound saves one mark. -/
theorem dv2minus_of_equality {q : ℕ} (hq : 7 ≤ q) (h₁ : DV1 q)
    (order : ∀ m : ℕ, 2 ≤ m → m < q ^ 2 →
      ∀ A : Inc (Fin m) (Fin (N q)), Free A →
        A.card = q * m + q ^ 2 + 1 → q = (q ^ 2 + 1 - m) ^ 2) :
    DV2minus q := by
  intro A hA
  have hsq : 49 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  have h := h₁ (q ^ 2 - 1) (by omega) (by omega) A hA
  have hne : A.card ≠ q * (q ^ 2 - 1) + q ^ 2 + 1 := by
    intro he
    have heq := order (q ^ 2 - 1) (by omega) (by omega) A hA he
    rw [show q ^ 2 + 1 - (q ^ 2 - 1) = 2 by omega] at heq
    omega
  have hle := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hne)
  rw [Nat.mul_sub, Nat.mul_one] at hle
  have hmul : q ≤ q * q ^ 2 := Nat.le_mul_of_pos_right q (by omega)
  rwa [k, Nat.add_mul, Nat.one_mul, Nat.sub_add_comm hmul]

end Grid.Davies
