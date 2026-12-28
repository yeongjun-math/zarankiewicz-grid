module

public import Grid.Local.Intersection
public import Grid.Paths.Forced

/-! Degree and support changes in the two moves of direct 16, Part II. -/

namespace Grid.Induction

variable {q δ : ℕ} {A : Board (n q)} {i y p z : Fin (n q)}

private theorem transpose_insert (A : Board (n q)) (i p) :
    transpose (insert (i,p) A) = insert (p,i) (transpose A) := by
  ext ⟨j, r⟩
  simp [and_comm]

private theorem u_insert (he : (i,p) ∉ A) (j) :
    u q (insert (i,p) A) j = u q A j - if j = i then 1 else 0 := by
  by_cases hj : j = i
  · subst j
    have hrow : row (insert (i,p) A) i = insert p (row A i) := by ext; simp
    rw [u, u, rowDeg, rowDeg, hrow, Finset.card_insert_of_notMem (mt mem_row.mp he), ite_eq_left rfl]
    omega
  · have hrow : row (insert (i,p) A) j = row A j := by ext; simp [hj]
    rw [u, u, rowDeg, rowDeg, hrow, ite_eq_right hj, sub_zero]

private theorem v_insert (he : (i,p) ∉ A) (r) :
    v q (insert (i,p) A) r = v q A r - if r = p then 1 else 0 := by
  rw [← u_transpose, transpose_insert, u_insert (mt mem_transpose.mp he), u_transpose]

private theorem row_step (hb : Bounded (k q) A) (he : (i,p) ∉ A) (hi : i ∈ X q A) :
    let B := insert (i,p) A
    (∀ j, rowDeg B j ≤ k q) ∧ R q B ≤ R q A ∧ R q A ≤ R q B + 1 := by
  let B := insert (i,p) A
  have hsub : X q B ⊆ X q A := by
    intro j hj
    rw [mem_X, u_insert he] at hj
    rw [mem_X]
    split at hj <;> omega
  have hrev : X q A ⊆ insert i (X q B) := by
    intro j hj
    by_cases h : j = i
    · exact Finset.mem_insert.mpr (.inl h)
    · apply Finset.mem_insert_of_mem
      rw [mem_X, u_insert he, ite_eq_right h, sub_zero]
      exact mem_X.mp hj
  refine ⟨fun j => ?_, Finset.card_le_card hsub,
    (Finset.card_le_card hrev).trans (Finset.card_insert_le _ _)⟩
  have hu : 0 ≤ u q B j := by
    rw [u_insert he]
    by_cases h : j = i
    · subst j
      have := mem_X.mp hi
      rw [ite_eq_left rfl]
      omega
    · simpa [h] using hb.u_nonneg j
  exact Int.ofNat_le.mp (sub_nonneg.mp hu)

/-- A full endpoint would force at least two paths. -/
public theorem endpoints (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ + 3 ≤ k q) (he : (i,p) ∉ A) (hz : kappa A i p = 0) :
    i ∈ X q A ∧ p ∈ Y q A := by
  constructor
  · by_contra hn
    have hfull : colDeg (transpose A) i = k q := by
      rw [colDeg_transpose, u_eq_zero_iff.mp (hb.u_eq_zero hn)]
    have h := hf.transpose.kappa_full_lower (bounded_transpose_iff.mpr hb)
      (defect_transpose_iff.mpr hd) (mt mem_transpose.mp he) hfull
    rw [kappa_transpose] at h
    omega
  · by_contra hn
    have := hf.kappa_full_lower hb hd he (v_eq_zero_iff.mp (hb.v_eq_zero hn))
    omega

/-- One insertion costs exactly one unit of actual deficit and removes
at most one row and at most one column from the two supports. -/
public theorem insert_step (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hpos : 1 ≤ δ) (hδ : δ + 3 ≤ k q) (hn : ¬ Saturated A) :
    ∃ B, A ⊆ B ∧ Free B ∧ Bounded (k q) B ∧ Defect q B (δ - 1) ∧
      R q B + S q B ≤ R q A + S q A ∧ R q A + S q A ≤ R q B + S q B + 2 := by
  obtain ⟨⟨i,p⟩, h⟩ := not_forall.mp hn
  obtain ⟨he, hfree⟩ := not_imp.mp h
  have hf' := not_not.mp hfree
  obtain ⟨hi, hp⟩ := endpoints hf hb hd hδ he ((hf.insert_iff he).mp hf')
  obtain ⟨hr, hr₁, hr₂⟩ := row_step hb he hi
  have ht := row_step (bounded_transpose_iff.mpr hb) (mt mem_transpose.mp he)
    (by rwa [X_transpose])
  rw [← transpose_insert] at ht
  simp only [rowDeg_transpose, R_transpose] at ht
  obtain ⟨hc, hc₁, hc₂⟩ := ht
  refine ⟨insert (i,p) A, Finset.subset_insert _ _, hf', ⟨hr, hc⟩, ?_, by omega, by omega⟩
  have he' : e (insert (i,p) A) = e A + 1 := Finset.card_insert_of_notMem he
  rw [Defect, he', ← hd]
  omega

/-- The receiving row becomes full, the donor stays deficient, and the
column degrees are unchanged. Count the two insertions over the same erasure. -/
public theorem exchange_step (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hp : Path A i p y z) (hi : u q A i = 1) (hy : 0 < u q A y) :
    let B := insert (i,p) (A.erase (y,p))
    Bounded (k q) B ∧ Defect q B δ ∧ R q B + 1 = R q A ∧ S q B = S q A := by
  let D := A.erase (y,p)
  let B := insert (i,p) D
  have hD : insert (y,p) D = A := Finset.insert_erase hp.2.2.2.2.2
  have hey : (y,p) ∉ D := Finset.notMem_erase _ _
  have hei : (i,p) ∉ D := fun h => hp.1 (Finset.mem_of_mem_erase h)
  have hu (j) : u q B j = u q A j + (if j = y then 1 else 0) - (if j = i then 1 else 0) := by
    have h := u_insert hey j
    rw [hD] at h
    rw [u_insert hei, h, sub_add_cancel]
  have hv (r) : v q B r = v q A r := by
    have h := v_insert hey r
    rw [hD] at h
    rw [v_insert hei, h]
  have hX : X q B = (X q A).erase i := by
    ext j
    rw [Finset.mem_erase, mem_X, mem_X, hu]
    by_cases h : j = i
    · subst j
      simp [hp.2.1.symm, hi]
    by_cases h' : j = y
    · subst j
      simp [h, hy, show 0 < u q A y + 1 by omega]
    simp [h, h']
  have hY : Y q B = Y q A := by ext r; rw [mem_Y, mem_Y, hv]
  have he : e B = e A := by
    have h := Finset.card_insert_of_notMem hey
    rw [hD] at h
    exact (Finset.card_insert_of_notMem hei).trans h.symm
  refine ⟨⟨fun j => ?_, fun r => ?_⟩, ?_, ?_, ?_⟩
  · have hn : 0 ≤ u q B j := by
      rw [hu]
      have := hb.u_nonneg j
      by_cases h : j = i
      · subst j
        simp [hp.2.1.symm, hi]
      rw [ite_eq_right h, sub_zero]
      split <;> omega
    exact Int.ofNat_le.mp (sub_nonneg.mp hn)
  · have hn : 0 ≤ v q B r := (hv r).symm ▸ hb.v_nonneg r
    exact Int.ofNat_le.mp (sub_nonneg.mp hn)
  · change Defect q B δ
    rw [Defect, he]
    exact hd
  · change R q B + 1 = R q A
    rw [R, hX]
    exact Finset.card_erase_add_one (mem_X.mpr (by omega))
  · exact congrArg Finset.card hY

end Grid.Induction
