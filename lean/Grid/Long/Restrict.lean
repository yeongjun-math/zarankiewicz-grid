module

public import Grid.Paths.Basic
public import Grid.Plane.Reindex

/-! Keep selected rows and columns, with the original coordinates as subtype values. -/

@[expose] public section
namespace Grid.Long

variable {R C : Type} [DecidableEq R] [DecidableEq C]

def restrict (A : Inc R C) (s : Finset R) (t : Finset C) : Inc ↥s ↥t :=
  Finset.univ.filter fun x => (x.1.val, x.2.val) ∈ A

@[simp] theorem mem_restrict {A : Inc R C} {s : Finset R} {t : Finset C}
    {i : ↥s} {p : ↥t} : (i, p) ∈ restrict A s t ↔ (i.val, p.val) ∈ A := by
  simp [restrict]

theorem free_restrict [Fintype C] {A : Inc R C} (hf : Free A) (s : Finset R) (t : Finset C) :
    Free (restrict A s t) := by
  apply free_iff_no_rectangle.mpr
  intro i j p r hij hpr a b c d
  exact free_iff_no_rectangle.mp hf (mt Subtype.ext hij) (mt Subtype.ext hpr)
    (mem_restrict.mp a) (mem_restrict.mp b) (mem_restrict.mp c) (mem_restrict.mp d)

theorem rowDeg_restrict [Fintype C] (A : Inc R C) (s : Finset R) (t : Finset C) (i : ↥s) :
    rowDeg (restrict A s t) i = (row A i.val ∩ t).card := by
  apply Finset.card_bij (fun p _ => p.val)
  · exact fun p hp => Finset.mem_inter.mpr
      ⟨mem_row.mpr (mem_restrict.mp (mem_row.mp hp)), p.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro p hp
    obtain ⟨ha, ht⟩ := Finset.mem_inter.mp hp
    exact ⟨⟨p, ht⟩, mem_row.mpr (mem_restrict.mpr (mem_row.mp ha)), rfl⟩

theorem colDeg_restrict [Fintype R] (A : Inc R C) (s : Finset R) (t : Finset C) (p : ↥t) :
    colDeg (restrict A s t) p = (col A p.val ∩ s).card := by
  apply Finset.card_bij (fun i _ => i.val)
  · exact fun i hi => Finset.mem_inter.mpr
      ⟨mem_col.mpr (mem_restrict.mp (mem_col.mp hi)), i.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro i hi
    obtain ⟨ha, hs⟩ := Finset.mem_inter.mp hi
    exact ⟨⟨i, hs⟩, mem_col.mpr (mem_restrict.mpr (mem_col.mp ha)), rfl⟩

theorem e_restrict [Fintype C] (A : Inc R C) (s : Finset R) (t : Finset C) :
    e (restrict A s t) = ∑ i ∈ s, (row A i ∩ t).card := by
  rw [← rowSum_eq_e, rowSum]
  simp only [rowDeg_restrict]
  exact Finset.sum_attach s (fun i => (row A i ∩ t).card)

end Grid.Long
