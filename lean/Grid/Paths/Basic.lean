module

public import Grid.Core.Basic

/-! Rectangle tests and degree counts for finite incidence arrays. -/

public section

namespace Grid

variable {I C : Type} {A B : Inc I C} {i j : I} {p r : C}

@[simp] theorem mem_transpose : (p, i) ∈ transpose A ↔ (i, p) ∈ A := by
  rw [transpose, Finset.mem_map]
  constructor
  · rintro ⟨⟨j, r⟩, h, he⟩
    change (r, j) = (p, i) at he
    cases he
    exact h
  · exact fun h => ⟨(i, p), h, rfl⟩

@[simp] theorem transpose_transpose (A : Inc I C) : transpose (transpose A) = A := by
  apply Finset.ext
  rintro ⟨i, p⟩
  simp

@[simp] theorem e_transpose (A : Inc I C) : e (transpose A) = e A :=
  Finset.card_map _

theorem transpose_mono (h : A ⊆ B) : transpose A ⊆ transpose B := by
  rintro ⟨p, i⟩ hp
  exact mem_transpose.mpr (h (mem_transpose.mp hp))

variable [DecidableEq I] [DecidableEq C]

section
variable [Fintype C]

@[simp] theorem mem_row : p ∈ row A i ↔ (i, p) ∈ A := by simp [row]

@[simp] theorem col_transpose (A : Inc I C) (i : I) : col (transpose A) i = row A i := by
  apply Finset.ext
  simp [col]

@[simp] theorem colDeg_transpose (A : Inc I C) (i : I) :
    colDeg (transpose A) i = rowDeg A i := by simp [colDeg, rowDeg]

theorem Free.col_eq (h : Free A) (hij : i ≠ j)
    (hip : (i, p) ∈ A) (hjp : (j, p) ∈ A) (hir : (i, r) ∈ A) (hjr : (j, r) ∈ A) :
    p = r :=
  Finset.card_le_one_iff.mp (h i j hij)
    (Finset.mem_inter.mpr ⟨mem_row.mpr hip, mem_row.mpr hjp⟩)
    (Finset.mem_inter.mpr ⟨mem_row.mpr hir, mem_row.mpr hjr⟩)

theorem Free.row_eq (h : Free A) (hpr : p ≠ r)
    (hip : (i, p) ∈ A) (hir : (i, r) ∈ A) (hjp : (j, p) ∈ A) (hjr : (j, r) ∈ A) :
    i = j :=
  Decidable.byContradiction fun hij => hpr (h.col_eq hij hip hjp hir hjr)

/-- The four-corner test, in row-major order. -/
theorem free_iff_no_rectangle : Free A ↔
    ∀ ⦃i j : I⦄ ⦃p r : C⦄, i ≠ j → p ≠ r →
      (i, p) ∈ A → (i, r) ∈ A → (j, p) ∈ A → (j, r) ∈ A → False := by
  constructor
  · exact fun h _ _ _ _ hij hpr hip hir hjp hjr => hpr (h.col_eq hij hip hjp hir hjr)
  · intro h i j hij
    apply Finset.card_le_one_iff.mpr
    intro p r hp hr
    rw [Finset.mem_inter, mem_row, mem_row] at hp hr
    exact Decidable.byContradiction fun hpr => h hij hpr hp.1 hr.1 hp.2 hr.2

theorem Free.mono (h : Free B) (hAB : A ⊆ B) : Free A :=
  free_iff_no_rectangle.mpr fun _ _ _ _ hij hpr hip hir hjp hjr =>
    free_iff_no_rectangle.mp h hij hpr (hAB hip) (hAB hir) (hAB hjp) (hAB hjr)

end

section
variable [Fintype I]

@[simp] theorem mem_col : i ∈ col A p ↔ (i, p) ∈ A := by simp [col]

@[simp] theorem row_transpose (A : Inc I C) (p : C) : row (transpose A) p = col A p := by
  apply Finset.ext
  simp

@[simp] theorem rowDeg_transpose (A : Inc I C) (p : C) :
    rowDeg (transpose A) p = colDeg A p := by simp [colDeg, rowDeg]

end

variable [Fintype I] [Fintype C]

theorem Free.transpose (h : Free A) : Free (Grid.transpose A) := by
  apply free_iff_no_rectangle.mpr
  intro p r i j hpr hij hpi hpj hri hrj
  exact free_iff_no_rectangle.mp h hij hpr (mem_transpose.mp hpi) (mem_transpose.mp hri)
    (mem_transpose.mp hpj) (mem_transpose.mp hrj)

@[simp] theorem free_transpose_iff : Free (transpose A) ↔ Free A :=
  ⟨fun h => by simpa using h.transpose, Free.transpose⟩

theorem free_iff_cols :
    Free A ↔ ∀ p r : C, p ≠ r → (col A p ∩ col A r).card ≤ 1 := by
  rw [← free_transpose_iff]
  simp only [Free, row_transpose]

variable {b : ℕ}

@[simp] theorem regular_transpose_iff : Regular b (transpose A) ↔ Regular b A := by
  simp only [Regular, rowDeg_transpose, colDeg_transpose, and_comm]

@[simp] theorem bounded_transpose_iff : Bounded b (transpose A) ↔ Bounded b A := by
  simp only [Bounded, rowDeg_transpose, colDeg_transpose, and_comm]

theorem Completes.transpose (h : Completes b A B) :
    Completes b (Grid.transpose A) (Grid.transpose B) :=
  ⟨transpose_mono h.1, h.2.1.transpose, regular_transpose_iff.mpr h.2.2⟩

/-- Count marks by the fibers of the first projection. -/
theorem rowSum_eq_e (A : Inc I C) : rowSum A = e A := by
  unfold rowSum rowDeg e
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.card_bij (fun p _ => (i, p))
  · exact fun p hp => Finset.mem_filter.mpr ⟨mem_row.mp hp, rfl⟩
  · exact fun _ _ _ _ he => (Prod.mk.inj he).2
  · rintro ⟨j, p⟩ hjp
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hjp
    change j = i at he
    subst j
    exact ⟨p, mem_row.mpr hm, rfl⟩

theorem colSum_eq_e (A : Inc I C) : colSum A = e A := by
  simpa only [rowSum, rowDeg_transpose, e_transpose, colSum] using rowSum_eq_e (transpose A)

theorem Regular.e_eq (h : Regular b A) : e A = b * Fintype.card I := by
  rw [← rowSum_eq_e, rowSum]
  simp only [h.1, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_comm]

end Grid
