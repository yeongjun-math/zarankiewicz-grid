module

public import Grid.Paths.Regular
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Transposition and the two actual deficit sums on an n-board. -/

public section

namespace Grid

variable {q δ : ℕ} {A : Board (n q)} {i p : Fin (n q)}

@[simp] theorem mem_X : i ∈ X q A ↔ 0 < u q A i := by simp [X]
@[simp] theorem mem_Y : p ∈ Y q A ↔ 0 < v q A p := by simp [Y]

@[simp] theorem defect_transpose_iff : Defect q (transpose A) δ ↔ Defect q A δ := by
  simp [Defect]

section
variable (q) (A)

@[simp] theorem u_transpose (p) : u q (transpose A) p = v q A p := by simp [u, v]
@[simp] theorem v_transpose (i) : v q (transpose A) i = u q A i := by simp [u, v]
@[simp] theorem X_transpose : X q (transpose A) = Y q A := by simp [X, Y]
@[simp] theorem Y_transpose : Y q (transpose A) = X q A := by simp [X, Y]
@[simp] theorem R_transpose : R q (transpose A) = S q A := by simp [R, S]
@[simp] theorem S_transpose : S q (transpose A) = R q A := by simp [R, S]
@[simp] theorem J_transpose (p) : J q (transpose A) p = a q A p := by simp [J, a]
@[simp] theorem a_transpose (i) : a q (transpose A) i = J q A i := by simp [J, a]
@[simp] theorem E_transpose (p) : E q (transpose A) p = F q A p := by simp [E, F]
@[simp] theorem F_transpose (i) : F q (transpose A) i = E q A i := by simp [E, F]

end

theorem u_eq_zero_iff : u q A i = 0 ↔ rowDeg A i = k q := by unfold u; omega
theorem v_eq_zero_iff : v q A p = 0 ↔ colDeg A p = k q := by unfold v; omega

theorem Bounded.u_nonneg (hb : Bounded (k q) A) (i) : 0 ≤ u q A i := by
  have := hb.1 i
  unfold u
  omega

theorem Bounded.v_nonneg (hb : Bounded (k q) A) (p) : 0 ≤ v q A p := by
  have := hb.2 p
  unfold v
  omega

theorem Bounded.u_eq_zero (hb : Bounded (k q) A) (hi : i ∉ X q A) : u q A i = 0 :=
  le_antisymm (le_of_not_gt (mt mem_X.mpr hi)) (hb.u_nonneg i)

theorem Bounded.v_eq_zero (hb : Bounded (k q) A) (hp : p ∉ Y q A) : v q A p = 0 :=
  le_antisymm (le_of_not_gt (mt mem_Y.mpr hp)) (hb.v_nonneg p)

/-- The sum in ℤ does not require a bound on the individual degrees. -/
theorem Defect.sum_u (hd : Defect q A δ) : ∑ i, u q A i = (δ : ℤ) := by
  have h : ∑ i, rowDeg A i = e A := rowSum_eq_e A
  unfold u
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Nat.cast_sum, h, ← Nat.cast_mul, Nat.mul_comm, ← hd]
  omega

theorem Defect.sum_v (hd : Defect q A δ) : ∑ p, v q A p = (δ : ℤ) := by
  simpa only [u_transpose] using (defect_transpose_iff.mpr hd).sum_u

theorem Defect.sum_X (hd : Defect q A δ) (hb : Bounded (k q) A) :
    ∑ i ∈ X q A, u q A i = (δ : ℤ) :=
  (Finset.sum_subset (Finset.subset_univ _) (fun _ _ hi => hb.u_eq_zero hi)).trans hd.sum_u

theorem Defect.sum_Y (hd : Defect q A δ) (hb : Bounded (k q) A) :
    ∑ p ∈ Y q A, v q A p = (δ : ℤ) := by
  simpa only [X_transpose, u_transpose] using
    (defect_transpose_iff.mpr hd).sum_X (bounded_transpose_iff.mpr hb)

theorem Bounded.card_inter_X_le (hb : Bounded (k q) A) (s : Finset (Fin (n q))) :
    ((s ∩ X q A).card : ℤ) ≤ ∑ i ∈ s, u q A i := by
  calc
    _ = ∑ _i ∈ s ∩ X q A, (1 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ s ∩ X q A, u q A i := Finset.sum_le_sum fun i hi => by
      have := mem_X.mp (Finset.mem_inter.mp hi).2
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      (fun i _ _ => hb.u_nonneg i)

theorem Bounded.a_le_F (hb : Bounded (k q) A) (p) : (a q A p : ℤ) ≤ F q A p :=
  hb.card_inter_X_le (col A p)

theorem Bounded.J_le_E (hb : Bounded (k q) A) (i) : (J q A i : ℤ) ≤ E q A i := by
  simpa only [a_transpose, F_transpose] using (bounded_transpose_iff.mpr hb).a_le_F i

/-- Reserve at least one unit for every deficient line outside s. -/
theorem Defect.sum_u_add_outside (hd : Defect q A δ) (hb : Bounded (k q) A)
    (s : Finset (Fin (n q))) :
    (∑ i ∈ s, u q A i) + ((X q A \ s).card : ℤ) ≤ δ := by
  have h := hb.card_inter_X_le (Finset.univ \ s)
  have he : (Finset.univ \ s) ∩ X q A = X q A \ s := by ext; simp [and_comm]
  rw [he] at h
  have hs := Finset.sum_sdiff (f := u q A) (Finset.subset_univ s)
  rw [hd.sum_u] at hs
  omega

theorem Defect.sum_v_add_outside (hd : Defect q A δ) (hb : Bounded (k q) A)
    (s : Finset (Fin (n q))) :
    (∑ p ∈ s, v q A p) + ((Y q A \ s).card : ℤ) ≤ δ := by
  simpa only [X_transpose, u_transpose] using
    (defect_transpose_iff.mpr hd).sum_u_add_outside (bounded_transpose_iff.mpr hb) s

theorem Defect.R_le (hd : Defect q A δ) (hb : Bounded (k q) A) : R q A ≤ δ := by
  simpa [R] using hd.sum_u_add_outside hb ∅

theorem Defect.S_le (hd : Defect q A δ) (hb : Bounded (k q) A) : S q A ≤ δ := by
  simpa only [R_transpose] using (defect_transpose_iff.mpr hd).R_le (bounded_transpose_iff.mpr hb)

theorem Defect.u_add_R_le (hd : Defect q A δ) (hb : Bounded (k q) A) (i) :
    u q A i + R q A ≤ (δ : ℤ) + 1 := by
  have hs := hd.sum_u_add_outside hb {i}
  rw [Finset.sum_singleton] at hs
  have hc := Finset.card_le_card_sdiff_add_card (s := X q A) (t := {i})
  rw [Finset.card_singleton] at hc
  unfold R
  omega

theorem Defect.v_add_S_le (hd : Defect q A δ) (hb : Bounded (k q) A) (p) :
    v q A p + S q A ≤ (δ : ℤ) + 1 := by
  simpa only [u_transpose, R_transpose] using
    (defect_transpose_iff.mpr hd).u_add_R_le (bounded_transpose_iff.mpr hb) p

theorem Defect.E_add_S_le (hd : Defect q A δ) (hb : Bounded (k q) A) (i) :
    E q A i + S q A ≤ (δ : ℤ) + J q A i := by
  have hc := Finset.card_sdiff_add_card_inter (Y q A) (row A i)
  rw [Finset.inter_comm] at hc
  have hs := hd.sum_v_add_outside hb (row A i)
  unfold E S J
  omega

theorem Defect.F_add_R_le (hd : Defect q A δ) (hb : Bounded (k q) A) (p) :
    F q A p + R q A ≤ (δ : ℤ) + a q A p := by
  simpa only [E_transpose, S_transpose, J_transpose] using
    (defect_transpose_iff.mpr hd).E_add_S_le (bounded_transpose_iff.mpr hb) p

/-- A blank leaves the entire deficit of i outside the rows through p. -/
theorem Defect.F_add_u_le (hd : Defect q A δ) (hb : Bounded (k q) A) (he : (i,p) ∉ A) :
    F q A p + u q A i ≤ δ := by
  have h := hd.sum_u_add_outside hb (insert i (col A p))
  rw [Finset.sum_insert (mt mem_col.mp he)] at h
  unfold F
  omega

theorem Defect.E_add_v_le (hd : Defect q A δ) (hb : Bounded (k q) A) (he : (i,p) ∉ A) :
    E q A i + v q A p ≤ δ := by
  simpa only [F_transpose, u_transpose] using
    (defect_transpose_iff.mpr hd).F_add_u_le (bounded_transpose_iff.mpr hb) (mt mem_transpose.mp he)

end Grid
