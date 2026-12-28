module

public import Grid.Local.Defect

/-! Other points and other lines, counted before restricting to full degree. -/

@[expose] public section

namespace Grid

section
variable {I C : Type}
variable {A : Inc I C} {i j : I} {x p : C}

theorem NoJoin.symm (h : NoJoin A x p) : NoJoin A p x :=
  ⟨h.1.symm, fun i hip hix => h.2 i hix hip⟩

variable [DecidableEq I] [DecidableEq C] [Fintype I] [Fintype C]

/-- The dual of missedPoints. Even an empty line does not avoid itself. -/
def avoidLines (A : Inc I C) (i : I) : Finset I := missedPoints (transpose A) i

@[simp] theorem missedPoints_transpose (A : Inc I C) (i : I) :
    missedPoints (transpose A) i = avoidLines A i := rfl

@[simp] theorem avoidLines_transpose (A : Inc I C) (p : C) :
    avoidLines (transpose A) p = missedPoints A p := by rw [avoidLines, transpose_transpose]

theorem mem_avoidLines : j ∈ avoidLines A i ↔ i ≠ j ∧ Disjoint (row A i) (row A j) := by
  simp only [avoidLines, mem_missedPoints, NoJoin, mem_transpose, Finset.disjoint_left,
    mem_row]

theorem avoidLines_symm (h : j ∈ avoidLines A i) : i ∈ avoidLines A j :=
  mem_missedPoints.mpr (mem_missedPoints.mp h).symm

theorem disjoint_missedPoints (hx : x ∈ row A i) : Disjoint (row A i) (missedPoints A x) :=
  Finset.disjoint_left.mpr fun _ hp hm => (mem_missedPoints.mp hm).2 i (mem_row.mp hx) (mem_row.mp hp)

/-- At a blank the two path projections count joined points and meeting lines.
The second count uses the same ordered paths with their coordinates exchanged. -/
theorem Free.kappa_add_card_avoid (hf : Free A) (he : (i,p) ∉ A) :
    kappa A i p + (col A p ∩ avoidLines A i).card = colDeg A p := by
  simpa only [kappa_transpose, row_transpose, rowDeg_transpose, avoidLines] using
    hf.transpose.kappa_add_card_missed (mt mem_transpose.mp he)

end

variable {q : ℕ} {A : Board (n q)} {i j x p : Fin (n q)}

/-- Each row in the pencil contains p, so the natural subtraction in S01 is exact.
The deficits are signed and need no global degree bound for this identity. -/
theorem Free.card_missedPoints (hf : Free A) (p) :
    ((missedPoints A p).card : ℤ) = 1 + ((k q : ℤ) - 1) * v q A p + F q A p := by
  have hs : (↑(n q - 1) : ℤ) = 1 + (k q : ℤ) * ((k q : ℤ) - 1) := by
    simp only [n, N, k, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    ring
  have h := hf.card_missedPoints_add p
  rw [Fintype.card_fin] at h
  have hc := congrArg (Nat.cast : ℕ → ℤ) h
  rw [Nat.cast_add, hs] at hc
  have ht : (↑(∑ i ∈ col A p, (rowDeg A i - 1)) : ℤ) + F q A p =
      (colDeg A p : ℤ) * ((k q : ℤ) - 1) := by
    rw [F, Nat.cast_sum, ← Finset.sum_add_distrib, colDeg, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro i hi
    have hpos : 0 < rowDeg A i := Finset.card_pos.mpr ⟨p, mem_row.mpr (mem_col.mp hi)⟩
    unfold u
    omega
  calc
    _ = 1 + (k q : ℤ) * ((k q : ℤ) - 1) -
        (colDeg A p : ℤ) * ((k q : ℤ) - 1) + F q A p := by omega
    _ = _ := by unfold v; ring

theorem Free.card_avoidLines (hf : Free A) (i) :
    ((avoidLines A i).card : ℤ) = 1 + ((k q : ℤ) - 1) * u q A i + E q A i := by
  simpa only [avoidLines, v_transpose, F_transpose] using hf.transpose.card_missedPoints i

/-- Other points with no common line with a full point. -/
theorem Noncollinear (hf : Free A) (hp : colDeg A p = k q) :
    ((missedPoints A p).card : ℤ) = 1 + F q A p := by
  rw [hf.card_missedPoints, v_eq_zero_iff.mpr hp, mul_zero, add_zero]

/-- Other lines disjoint from a full line, including deficient ones. -/
theorem Avoidance (hf : Free A) (hi : rowDeg A i = k q) :
    ((avoidLines A i).card : ℤ) = 1 + E q A i := by
  rw [hf.card_avoidLines, u_eq_zero_iff.mpr hi, mul_zero, add_zero]

/-- Direct 14 (2), also keeping the deficit of p when p is not full. -/
theorem Free.avoid_through (hf : Free A) (he : (i,p) ∉ A) :
    ((col A p ∩ avoidLines A i).card : ℤ) + v q A p =
      u q A i + ((row A i ∩ missedPoints A p).card : ℤ) := by
  have := hf.kappa_add_card_missed he
  have := hf.kappa_add_card_avoid he
  unfold u v
  omega

/-- A full avoiding line has at least 1 + vₓ points missed by x on i. -/
theorem Free.missed_on_avoiding (hf : Free A) (hx : x ∈ row A i)
    (hj : j ∈ avoidLines A i) (hfull : rowDeg A j = k q) :
    1 + v q A x ≤ ((row A j ∩ missedPoints A x).card : ℤ) := by
  have he : (j,x) ∉ A := fun h =>
    Finset.disjoint_left.mp (mem_avoidLines.mp hj).2 hx (mem_row.mpr h)
  have hpos : 0 < (col A x ∩ avoidLines A j).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr
      ⟨mem_col.mpr (mem_row.mp hx), avoidLines_symm hj⟩⟩
  have h := hf.avoid_through he
  rw [u_eq_zero_iff.mpr hfull] at h
  omega

end Grid
