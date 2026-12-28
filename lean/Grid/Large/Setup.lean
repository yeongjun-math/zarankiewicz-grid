module

public import Grid.Large.Basic

/-! Facts available to the clean-line argument, without a vacancy condition on either axis. -/

@[expose] public section
namespace Grid.LargeProof

structure Setup (q : ℕ) (A : Board (n q)) (δ : ℕ) : Prop where
  hq : 7 ≤ q
  hf : Free A
  hb : Bounded (k q) A
  hd : Defect q A δ
  hδ : δ + 3 ≤ k q
  hr : S q A ≤ R q A
  hl : k q ≤ R q A + S q A
  ho : ∀ ⦃i⦄, i ∈ X q A → ∃ x, Ordinary q A i x
  ht : ∀ ⦃i⦄, u q A i = 1 → Two q A i
  hone : ∀ ⦃i x⦄, i ∈ X q A → Ordinary q A i x → (missedPoints A x \ Y q A).card ≤ 1

def BothDef (q : ℕ) (A : Board (n q)) : Prop :=
  ∀ ⦃i x⦄, u q A i = 1 → Ordinary q A i x → missedPoints A x ⊆ Y q A

def fullLinks (q : ℕ) (A : Board (n q)) (i p : Fin (n q)) : Finset (Fin (n q)) :=
  links A i p \ X q A

def usage (q : ℕ) (A : Board (n q)) (i x M : Fin (n q)) : ℕ :=
  (pencil q A i x ∩ avoidLines A M).card

end Grid.LargeProof
