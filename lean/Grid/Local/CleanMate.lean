module

public import Grid.Local.Counts

/-! The unique mate of a clean line and its point dual. -/

@[expose] public section

namespace Grid

variable {q : ℕ} {A : Board (n q)} {i j x p : Fin (n q)}

def cleanLines (q : ℕ) (A : Board (n q)) : Finset (Fin (n q)) :=
  Finset.univ.filter fun i => rowDeg A i = k q ∧ J q A i = 0

def cleanPoints (q : ℕ) (A : Board (n q)) : Finset (Fin (n q)) :=
  cleanLines q (transpose A)

@[simp] theorem cleanLines_transpose (q) (A : Board (n q)) :
    cleanLines q (transpose A) = cleanPoints q A := rfl

@[simp] theorem cleanPoints_transpose (q) (A : Board (n q)) :
    cleanPoints q (transpose A) = cleanLines q A := by rw [cleanPoints, transpose_transpose]

@[simp] theorem mem_cleanLines : i ∈ cleanLines q A ↔ rowDeg A i = k q ∧ J q A i = 0 := by
  simp [cleanLines]

@[simp] theorem mem_cleanPoints : p ∈ cleanPoints q A ↔ colDeg A p = k q ∧ a q A p = 0 := by
  simp only [cleanPoints, mem_cleanLines, rowDeg_transpose, J_transpose]

theorem J_eq_zero_iff : J q A i = 0 ↔ Disjoint (row A i) (Y q A) := by
  rw [J, Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

theorem a_eq_zero_iff : a q A p = 0 ↔ Disjoint (col A p) (X q A) := by
  rw [a, Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

theorem Bounded.E_eq_zero (hb : Bounded (k q) A) (hJ : J q A i = 0) : E q A i = 0 :=
  Finset.sum_eq_zero fun _ hx =>
    hb.v_eq_zero (Finset.disjoint_left.mp (J_eq_zero_iff.mp hJ) hx)

theorem Bounded.F_eq_zero (hb : Bounded (k q) A) (ha : a q A p = 0) : F q A p = 0 :=
  Finset.sum_eq_zero fun _ hi =>
    hb.u_eq_zero (Finset.disjoint_left.mp (a_eq_zero_iff.mp ha) hi)

theorem Free.unique_avoid (hf : Free A) (hi : rowDeg A i = k q) (hE : E q A i = 0) :
    ∃! j, j ∈ avoidLines A i := by
  have hc : (avoidLines A i).card = 1 := by
    have h := Avoidance hf hi
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  simp only [hj, Finset.mem_singleton]
  exact ⟨j, rfl, fun _ h => h⟩

/-- A missed full point has some line avoiding i. Uniqueness identifies that line
with the given mate, with no ordinariness assumption on x. -/
theorem Free.mate_contains (hf : Free A) (hi : rowDeg A i = k q)
    (hu : ∃! l, l ∈ avoidLines A i) (hj : j ∈ avoidLines A i)
    (hx : x ∈ row A i) (hxp : NoJoin A x p) (hp : colDeg A p = k q) :
    p ∈ row A j := by
  have he : (i,p) ∉ A := hxp.2 i (mem_row.mp hx)
  have hpos : 0 < (row A i ∩ missedPoints A p).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, mem_missedPoints.mpr hxp.symm⟩⟩
  have h := hf.avoid_through he
  rw [u_eq_zero_iff.mpr hi, v_eq_zero_iff.mpr hp] at h
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < (col A p ∩ avoidLines A i).card by omega)
  obtain ⟨hlp, hli⟩ := Finset.mem_inter.mp hl
  rw [← hu.unique hli hj]
  exact mem_row.mpr (mem_col.mp hlp)

/-- Uniqueness is among *all* other disjoint lines. The mate need not be full. -/
theorem CleanMate (hf : Free A) (hb : Bounded (k q) A)
    (hi : rowDeg A i = k q) (hJ : J q A i = 0) :
    (∃! j, j ∈ avoidLines A i) ∧
    ∀ j ∈ avoidLines A i, ∀ x ∈ row A i, ∀ p, NoJoin A x p → colDeg A p = k q → p ∈ row A j := by
  have hu := hf.unique_avoid hi (hb.E_eq_zero hJ)
  exact ⟨hu, fun _ hj _ hx _ => hf.mate_contains hi hu hj hx⟩

/-- At a full point with no deficient lines, its unique missed point lies on
each full line avoiding any line through the original point. -/
theorem CleanMate_dual (hf : Free A) (hb : Bounded (k q) A)
    (hp : colDeg A p = k q) (ha : a q A p = 0) :
    (∃! z, z ∈ missedPoints A p) ∧
    ∀ z ∈ missedPoints A p, ∀ i ∈ col A p, ∀ j, j ∈ avoidLines A i → rowDeg A j = k q →
      j ∈ col A z := by
  have h := CleanMate hf.transpose (bounded_transpose_iff.mpr hb)
    ((rowDeg_transpose A p).trans hp) ((J_transpose q A p).trans ha)
  simpa only [avoidLines, transpose_transpose, row_transpose, colDeg_transpose,
    mem_missedPoints] using h

end Grid
