module

public import Grid.Classes.Transport
public import Grid.Paths.Forced

/-! Type I. Delete actual incidences, with no restriction on how the deleted cells meet. -/

@[expose] public section
namespace Grid.Classes
open Finset

variable {q : ℕ} {A B D : Board (n q)}

/-- Type I is a construction by deletion on a free regular n-board. -/
def RegularType (q : ℕ) (A : Board (n q)) : Prop :=
  ∃ B D : Board (n q), Free B ∧ Regular (k q) B ∧ D ⊆ B ∧
    e D = k q - 3 ∧ Realizes (B \ D) A

/-- Local degrees in the original coordinates. D may meet any number of rows or columns. -/
theorem deletion_degrees (hr : Regular (k q) B) (hs : D ⊆ B) :
    (∀ i, rowDeg (B \ D) i + rowDeg D i = k q) ∧
    (∀ p, colDeg (B \ D) p + colDeg D p = k q) := by
  constructor
  · intro i
    have hi : row D i ⊆ row B i := fun _ h => mem_row.mpr (hs (mem_row.mp h))
    have he : row (B \ D) i = row B i \ row D i := by ext; simp
    rw [rowDeg, he, rowDeg, card_sdiff_add_card_eq_card hi]
    exact hr.1 i
  · intro p
    have hp : col D p ⊆ col B p := fun _ h => mem_col.mpr (hs (mem_col.mp h))
    have he : col (B \ D) p = col B p \ col D p := by ext; simp
    rw [colDeg, he, colDeg, card_sdiff_add_card_eq_card hp]
    exact hr.2 p

theorem boundary_defect (hq : 7 ≤ q) :
    Defect q A (k q - 3) ↔ e A = P q + 3 := by
  have h : k q * n q = P q + k q := by rw [n, P, Nat.mul_add, Nat.mul_one]
  have hk : 8 ≤ k q := Nat.succ_le_succ hq
  rw [Defect, h]
  omega

theorem RegularType.iff_completion (hq : 7 ≤ q) :
    RegularType q A ↔ e A = P q + 3 ∧ ∃ B, Completes (k q) A B := by
  constructor
  · rintro ⟨B,D,hf,hr,hs,he,h⟩
    refine ⟨(boundary_defect hq).mp ?_, h.completion.mpr ⟨B,sdiff_subset,hf,hr⟩⟩
    rw [Defect, h.marks, ← he]
    have hb := hr.e_eq
    rw [Fintype.card_fin] at hb
    exact (card_sdiff_add_card_eq_card hs).trans hb
  · rintro ⟨he,B,hc⟩
    refine ⟨B,B \ A,hc.2.1,hc.2.2,sdiff_subset,
      hc.card_sdiff ((boundary_defect hq).mpr he),?_⟩
    rw [Finset.sdiff_sdiff_eq_self hc.1]
    exact Realizes.refl _

theorem RegularType.result (h : RegularType q A) (hq : 7 ≤ q) :
    Free A ∧ e A = P q + 3 ∧ ∃! B, Completes (k q) A B := by
  obtain ⟨he,B,hc⟩ := (iff_completion hq).mp h
  exact ⟨hc.2.1.mono hc.1,he,B,hc,(Forced hq ((boundary_defect hq).mpr he)
    (by omega) hc).2⟩

end Grid.Classes
