module

public import Grid.Large.Setup

/-! Repeated incidences with deficient points on three distinct lines. -/

namespace Grid.LargeProof

open Finset

variable {q δ : ℕ} {A : Board (n q)}

/-- Direct 15 §6.3. Count each deficient point once in the union,
then allow one repeated incidence per pair of lines. -/
public theorem triple_bound (s : Setup q A δ) {i j l : Fin (n q)}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    J q A i + J q A j + J q A l ≤ S q A + 3 := by
  let T := fun m => row A m ∩ Y q A
  have h : ∀ ⦃m m'⦄, m ≠ m' → (T m ∩ T m').card ≤ 1 := by
    intro m m' hne
    exact le_trans (card_le_card (inter_subset_inter inter_subset_left inter_subset_left))
      (s.hf m m' hne)
  have h₁ := card_union_add_card_inter (T i) (T j)
  have h₂ := card_union_add_card_inter (T i ∪ T j) (T l)
  rw [union_inter_distrib_right] at h₂
  have h₃ := card_union_le (T i ∩ T l) (T j ∩ T l)
  have h₄ : (T i ∪ T j ∪ T l).card ≤ S q A :=
    card_le_card (union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right)
  have := h hij
  have := h hil
  have := h hjl
  change (T i).card + (T j).card + (T l).card ≤ S q A + 3
  omega

end Grid.LargeProof
