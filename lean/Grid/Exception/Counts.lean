module

public import Grid.Exception.Pencil

/-! Direct 16 I §2. The row i is an arbitrary chosen violation. -/

public section

namespace Grid.Violation

variable {q δ : ℕ} {A : Board (n q)} {i N x : Fin (n q)}

theorem card_fullRow (q) (A : Board (n q)) (i) :
    ((fullRow q A i).card : ℤ) + J q A i + u q A i = k q := by
  have := Finset.card_sdiff_add_card_inter (row A i) (Y q A)
  unfold fullRow J u rowDeg
  omega

theorem J_le (q) (A : Board (n q)) (i) : J q A i ≤ S q A :=
  Finset.card_le_card Finset.inter_subset_right

/-- The initial lower bound on m, before finding any ordinary point. -/
theorem full_lower (hb : Bounded (k q) A) (hd : Defect q A δ) (hub : δ + 3 ≤ k q)
    (hrs : S q A ≤ R q A) (i) : 2 ≤ (fullRow q A i).card := by
  have := hd.u_add_R_le hb i
  have := card_fullRow q A i
  have := J_le q A i
  omega

/-- Charge the two deficits and leave one unit for each remaining deficient row. -/
theorem pair_budget (hb : Bounded (k q) A) (hd : Defect q A δ) (hne : i ≠ N) :
    u q A i + u q A N ≤ δ ∧ u q A i + u q A N + R q A ≤ (δ : ℤ) + 2 := by
  have h := hd.sum_u_add_outside hb {i, N}
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at h
  have hc := Finset.card_le_card_sdiff_add_card (s := X q A) (t := {i, N})
  rw [Finset.card_pair hne] at hc
  unfold R
  omega

/-- If the two rows meet at a full point, their deficient points are disjoint. -/
theorem pair_inter (hf : Free A) (hne : i ≠ N) :
    eta q A i N ≤ 1 ∧ J q A i + J q A N + eta q A i N ≤ S q A + 1 := by
  let D := row A i ∩ Y q A
  let D' := row A N ∩ Y q A
  have hu : (D ∪ D').card ≤ S q A :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have he : D ∩ D' = (row A i ∩ row A N) ∩ Y q A := by
    ext p
    simp only [D, D', Finset.mem_inter]
    tauto
  have he' : fullRow q A i ∩ fullRow q A N = (row A i ∩ row A N) \ Y q A := by
    ext p
    simp only [fullRow, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h := Finset.card_union_add_card_inter D D'
  rw [he] at h
  have := Finset.card_sdiff_add_card_inter (row A i ∩ row A N) (Y q A)
  have := hf i N hne
  unfold eta
  rw [he']
  change _ ∧ D.card + D'.card + _ ≤ _
  omega

theorem full_diff (q) (A : Board (n q)) (i N) :
    ((fullRow q A N \ fullRow q A i).card : ℤ) + eta q A i N + J q A N + u q A N = k q := by
  have hc := Finset.card_sdiff_add_card_inter (fullRow q A N) (fullRow q A i)
  rw [Finset.inter_comm] at hc
  have := card_fullRow q A N
  unfold eta
  omega

private theorem missed_cost (hx : x ∈ row A i) :
    J q A i + (missedPoints A x ∩ Y q A).card ≤ S q A := by
  have hh : Disjoint (row A i ∩ Y q A) (missedPoints A x ∩ Y q A) :=
    (disjoint_missedPoints hx).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [J, ← Finset.card_union_of_disjoint hh]
  exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)

/-- Equations (1) and (2). Even when x is on several deficient lines, the
full missed points are exactly the full points of its mate off i. -/
theorem point_mate (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hub : δ + 3 ≤ k q) (hi : i ∈ X q A)
    (hbad : (S q A : ℤ) < u q A i + J q A i) (hx : x ∈ fullRow q A i) :
    ∃ N, x ∉ row A N ∧ Avoids q A x N ∧
      missedPoints A x \ Y q A = fullRow q A N \ fullRow q A i := by
  obtain ⟨hxi, hxy⟩ := Finset.mem_sdiff.mp hx
  have hv := hb.v_eq_zero hxy
  have hF : u q A i ≤ F q A x :=
    Finset.single_le_sum (fun j _ => hb.u_nonneg j) (mem_col.mpr (mem_row.mp hxi))
  have ht := missed_cost (q := q) hxi
  have hc := Noncollinear hf (v_eq_zero_iff.mp hv)
  have hm := Finset.card_sdiff_add_card_inter (missedPoints A x) (Y q A)
  have hK := hf.clean_through_lower hb hi hxi hv
  change _ ≤ K q A x + _ + _ at hK
  have ha : a q A x ≤ R q A := Finset.card_le_card Finset.inter_subset_right
  have := hd.u_add_R_le hb i
  let b := u q A i + J q A i - S q A
  have h₁ : 2 + b ≤ K q A x := by unfold b; omega
  have h₂ : 1 + b ≤ ((missedPoints A x \ Y q A).card : ℤ) := by unfold b; omega
  have hbpos : 1 ≤ b := by unfold b; omega
  obtain ⟨N, hN, havoid, hsub⟩ := mate hf hb (x := x) (by omega) (by omega)
  refine ⟨N, hN, havoid, Finset.Subset.antisymm ?_ ?_⟩
  · intro w hw
    obtain ⟨hmw, hnw⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hsub hw, hnw⟩,
      fun h => Finset.disjoint_left.mp (disjoint_missedPoints hxi) (Finset.mem_sdiff.mp h).1 hmw⟩
  · intro w hw
    obtain ⟨hwN, hwi⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hwN', hwY⟩ := Finset.mem_sdiff.mp hwN
    refine Finset.mem_sdiff.mpr ⟨mem_missedPoints.mpr ?_, hwY⟩
    by_contra hn
    have := K_le hf havoid hwN' (hb.v_eq_zero hwY) hn
    have := cost hf hb hd hxi (show w ∉ row A i from
      fun h => hwi (Finset.mem_sdiff.mpr ⟨h, hwY⟩))
    omega

/-- The equality behind (3), before estimating the two intersections. -/
theorem mate_count (hf : Free A) (hv : v q A x = 0)
    (hm : missedPoints A x \ Y q A = fullRow q A N \ fullRow q A i) :
    1 + F q A x + eta q A i N + J q A N + u q A N =
      (k q : ℤ) + (missedPoints A x ∩ Y q A).card := by
  have hc := Finset.card_sdiff_add_card_inter (missedPoints A x) (Y q A)
  rw [hm] at hc
  have := Noncollinear hf (v_eq_zero_iff.mp hv)
  have := full_diff q A i N
  omega

theorem excess_lower (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hub : δ + 3 ≤ k q) (hi : i ∈ X q A)
    (hbad : (S q A : ℤ) < u q A i + J q A i) (hx : x ∈ fullRow q A i) :
    (R q A : ℤ) - S q A - 1 + J q A i + (missedPoints A x ∩ Y q A).card ≤
      F q A x - u q A i := by
  obtain ⟨N, hN, _, hm⟩ := point_mate hf hb hd hub hi hbad hx
  obtain ⟨hxi, hxy⟩ := Finset.mem_sdiff.mp hx
  have hne : i ≠ N := fun he => hN (he ▸ hxi)
  have := mate_count hf (hb.v_eq_zero hxy) hm
  have := (pair_budget hb hd hne).2
  have := (pair_inter (q := q) hf hne).2
  omega

/-- Sum (3) on all m full points. For J ≥ 2 the gap between the two
bounds is (m - 1)(J - 2) + 1. -/
theorem J_le_one (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hub : δ + 3 ≤ k q) (hrs : S q A ≤ R q A) (hi : i ∈ X q A)
    (hbad : (S q A : ℤ) < u q A i + J q A i) : J q A i ≤ 1 := by
  have hm := full_lower hb hd hub hrs i
  have hl : (∑ _x ∈ fullRow q A i, ((J q A i : ℤ) - 1)) ≤
      ∑ x ∈ fullRow q A i, (F q A x - u q A i) := by
    apply Finset.sum_le_sum
    intro x hx
    have := excess_lower hf hb hd hub hi hbad hx
    omega
  rw [Finset.sum_const, nsmul_eq_mul] at hl
  have hu := hf.sum_F_sub_le hb hd (i := i) (s := fullRow q A i) Finset.sdiff_subset
  have := card_fullRow q A i
  by_contra hJ
  have hgap := mul_nonneg (show 0 ≤ ((fullRow q A i).card : ℤ) - 1 by omega)
    (show 0 ≤ (J q A i : ℤ) - 2 by omega)
  rw [sub_mul, one_mul, mul_sub, mul_two] at hgap
  rw [mul_sub, mul_one] at hl
  omega

theorem ordinary_lower (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hub : δ + 3 ≤ k q) (hrs : S q A ≤ R q A) (hi : i ∈ X q A)
    (hbad : (S q A : ℤ) < u q A i + J q A i) : 2 ≤ (ordinaryPoints q A i).card := by
  have hj := J_le_one hf hb hd hub hrs hi hbad
  have h := hf.ordinary_lower hb i
  rw [Finset.card_erase_of_mem hi] at h
  have hr : 0 < R q A := Finset.card_pos.mpr ⟨i, hi⟩
  have hu := hd.u_add_R_le hb i
  unfold R at hu hr
  unfold u at hu
  omega

theorem ordinary_full (hx : Ordinary q A i x) : x ∈ fullRow q A i :=
  Finset.mem_sdiff.mpr ⟨hx.1, fun h => (mem_Y.mp h).ne hx.2.1.symm⟩

/-- Direct 16 I (4). -/
theorem ordinary_bounds (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hub : δ + 3 ≤ k q) (hi : i ∈ X q A)
    (hbad : (S q A : ℤ) < u q A i + J q A i) (hx : Ordinary q A i x) :
    (R q A : ℤ) ≤ u q A i ∧ R q A + 1 ≤ (missedPoints A x \ Y q A).card := by
  have h := excess_lower hf hb hd hub hi hbad (ordinary_full hx)
  rw [hx.F_eq hb] at h
  have := hx.card_missedPoints hf hb
  have := Finset.card_sdiff_add_card_inter (missedPoints A x) (Y q A)
  omega

end Grid.Violation
