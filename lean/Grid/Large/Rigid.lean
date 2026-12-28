module

public import Grid.Large.Setup

/-! Equality data at the end of the two deficient partners count. -/

public section
namespace Grid.LargeProof

structure Rigid (q : ℕ) (A : Board (n q)) (δ : ℕ) : Prop where
  exactDef : δ + 3 = k q
  size : ∀ ⦃i⦄, u q A i = 1 → S q A = 2 * J q A i + 2
  lower : ∀ ⦃i⦄, u q A i = 1 → 3 ≤ J q A i
  outside : ∀ ⦃i p⦄, u q A i = 1 → p ∈ Y q A → (i,p) ∉ A → v q A p = 1
  joined : ∀ ⦃i x p⦄, u q A i = 1 → Ordinary q A i x → p ∈ missedPoints A x →
    kappa A i p = J q A i + 1
  separate : ∀ ⦃i M z⦄, u q A i = 1 → u q A M = 1 → M ≠ i →
    z ∈ row A i → z ∈ row A M → z ∈ Y q A

end Grid.LargeProof
