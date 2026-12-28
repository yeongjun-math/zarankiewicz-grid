module

public import Grid.Core.Basic

/-! Transport along independent row and column bijections, oriented as in
`Grid.reindex` (old coordinates to new coordinates). -/

public section

namespace Grid

variable {R C R' C' : Type} (f : R ≃ R') (g : C ≃ C')
  (A B : Inc R C) {b : ℕ}

@[simp] theorem e_reindex : e (reindex f g A) = e A :=
  Finset.card_map _

@[simp] theorem mem_reindex (i : R) (p : C) :
    (f i, g p) ∈ reindex f g A ↔ (i, p) ∈ A := by
  simp [reindex, Finset.mem_map_equiv]

@[simp] theorem reindex_symm :
    reindex f.symm g.symm (reindex f g A) = A := by
  apply Finset.ext
  rintro ⟨i, p⟩
  simp [reindex, Finset.mem_map_equiv]

theorem reindex_subset_reindex :
    reindex f g A ⊆ reindex f g B ↔ A ⊆ B :=
  Finset.map_subset_map

variable [DecidableEq R] [DecidableEq C] [DecidableEq R'] [DecidableEq C']

section Rows
variable [Fintype C] [Fintype C']

theorem row_reindex (i : R) :
    row (reindex f g A) (f i) = (row A i).map g.toEmbedding := by
  apply Finset.ext
  intro p
  simp [row, reindex, Finset.mem_map_equiv]

@[simp] theorem rowDeg_reindex (i : R) :
    rowDeg (reindex f g A) (f i) = rowDeg A i := by
  rw [rowDeg, row_reindex, Finset.card_map, rowDeg]

theorem row_inter_card_reindex (i j : R) :
    (row (reindex f g A) (f i) ∩ row (reindex f g A) (f j)).card =
      (row A i ∩ row A j).card := by
  rw [row_reindex, row_reindex, ← Finset.map_inter, Finset.card_map]

theorem free_reindex_iff : Free (reindex f g A) ↔ Free A := by
  simp only [Free, ← f.forall_congr_right, f.injective.ne_iff, row_inter_card_reindex]

end Rows

section Columns
variable [Fintype R] [Fintype R']

theorem col_reindex (p : C) :
    col (reindex f g A) (g p) = (col A p).map f.toEmbedding := by
  apply Finset.ext
  intro i
  simp [col, reindex, Finset.mem_map_equiv]

@[simp] theorem colDeg_reindex (p : C) :
    colDeg (reindex f g A) (g p) = colDeg A p := by
  rw [colDeg, col_reindex, Finset.card_map, colDeg]

theorem col_inter_card_reindex (p r : C) :
    (col (reindex f g A) (g p) ∩ col (reindex f g A) (g r)).card =
      (col A p ∩ col A r).card := by
  rw [col_reindex, col_reindex, ← Finset.map_inter, Finset.card_map]

end Columns

variable [Fintype R] [Fintype C] [Fintype R'] [Fintype C']

theorem regular_reindex_iff : Regular b (reindex f g A) ↔ Regular b A := by
  simp only [Regular, ← f.forall_congr_right, ← g.forall_congr_right,
    rowDeg_reindex, colDeg_reindex]

theorem bounded_reindex_iff : Bounded b (reindex f g A) ↔ Bounded b A := by
  simp only [Bounded, ← f.forall_congr_right, ← g.forall_congr_right,
    rowDeg_reindex, colDeg_reindex]

theorem completes_reindex_iff :
    Completes b (reindex f g A) (reindex f g B) ↔ Completes b A B := by
  rw [Completes, reindex_subset_reindex, free_reindex_iff, regular_reindex_iff, Completes]

/-- A completion on either board can be carried to the other board. -/
theorem Reindex :
    (∃ B, Completes b (reindex f g A) B) ↔ ∃ B, Completes b A B := by
  constructor
  · rintro ⟨D, hD⟩
    have h := (completes_reindex_iff f.symm g.symm _ _).2 hD
    rw [reindex_symm] at h
    exact ⟨_, h⟩
  · rintro ⟨D, hD⟩
    exact ⟨_, (completes_reindex_iff f g _ _).2 hD⟩

end Grid
