module

public import Grid.Local.Intersection
public import Mathlib.Tactic.Linarith

/-! Incidence counts for the large-sum argument of direct 15. -/

@[expose] public section

namespace Grid.LargeProof

variable {q : ℕ} {A : Board (n q)} {i p z : Fin (n q)}

def r (q : ℕ) (A : Board (n q)) (i p : Fin (n q)) : ℕ :=
  (col A p ∩ fullAvoidLines q A i).card

def negPts (q : ℕ) (A : Board (n q)) (i : Fin (n q)) : Finset (Fin (n q)) :=
  (Y q A \ row A i).filter fun z => (col A z ∩ avoidLines A i).card = 0

def links (A : Board (n q)) (i p : Fin (n q)) : Finset (Fin (n q)) :=
  col A p \ avoidLines A i

def units (q : ℕ) (A : Board (n q)) : Finset (Fin (n q)) :=
  (X q A).filter fun i => u q A i = 1

def pencil (q : ℕ) (A : Board (n q)) (i x : Fin (n q)) : Finset (Fin (n q)) :=
  (col A x).erase i ∩ cleanLines q A

/-- Partner conclusions for a unit line, including the joint full intersection bound. -/
def Two (q : ℕ) (A : Board (n q)) (i : Fin (n q)) : Prop :=
  ∀ ⦃x⦄, Ordinary q A i x →
    (∀ ⦃x'⦄, Ordinary q A i x' → missedPoints A x = missedPoints A x') ∧
    (∀ ⦃p⦄, p ∈ missedPoints A x →
      2 ≤ r q A i p ∧ 2 ≤ kappa A i p ∧ kappa A i p ≤ J q A i + 1) ∧
    (∀ ⦃p p' z z'⦄, p ∈ missedPoints A x → p' ∈ missedPoints A x →
      z ∈ row A i → z' ∈ row A i → v q A z = 0 → v q A z' = 0 →
      z ∉ missedPoints A p → z' ∉ missedPoints A p' → z = z')

@[simp] theorem mem_units : i ∈ units q A ↔ u q A i = 1 := by
  simp only [units, Finset.mem_filter, mem_X]
  omega

theorem card_links (hf : Free A) (he : (i,p) ∉ A) : (links A i p).card = kappa A i p := by
  have h := hf.kappa_add_card_avoid he
  unfold colDeg at h
  unfold links
  have := Finset.card_sdiff_add_card_inter (col A p) (avoidLines A i)
  omega

theorem off_row (hz : z ∈ row A i) (hp : p ∈ missedPoints A z) : (i,p) ∉ A :=
  fun h => (mem_missedPoints.mp hp).2 i (mem_row.mp hz) h

/-- The full-intersection bound of (A4). Each full avoiding line through
p uses a distinct missed point of z. -/
theorem r_le_F (hf : Free A) (_he : (i,p) ∉ A) (hz : z ∈ row A i)
    (hv : v q A z = 0) (hj : z ∉ missedPoints A p) : (r q A i p : ℤ) ≤ 1 + F q A z := by
  have hn : p ∉ missedPoints A z := fun h => hj (mem_missedPoints.mpr (mem_missedPoints.mp h).symm)
  have ha : (col A p ∩ fullAvoidLines q A i).card ≤ (missedPoints A z).card := by
    apply hf.pencil_le Finset.inter_subset_left hn
    intro j h
    obtain ⟨havo, hfull⟩ := mem_fullAvoidLines.mp (Finset.mem_inter.mp h).2
    have hc := hf.missed_on_avoiding (q := q) hz havo hfull
    obtain ⟨b, hb⟩ := Finset.card_pos.mp
      (show 0 < (row A j ∩ missedPoints A z).card by omega)
    exact ⟨b, (Finset.mem_inter.mp hb).2, (Finset.mem_inter.mp hb).1⟩
  rw [← Noncollinear hf (v_eq_zero_iff.mp hv)]
  unfold r
  exact_mod_cast ha

end Grid.LargeProof
