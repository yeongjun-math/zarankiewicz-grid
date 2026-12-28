module

public import Grid.Exception.Basic

/-! Clean lines through a point, their common mate, and the cost in direct 16 I (2). -/

public section

namespace Grid.Violation

variable {q δ : ℕ} {A : Board (n q)} {i N x y w : Fin (n q)}

/-- Two missed full points determine the same mate for every clean line through x. -/
theorem mate (hf : Free A) (hb : Bounded (k q) A) (hk : 0 < K q A x)
    (hm : 2 ≤ (missedPoints A x \ Y q A).card) :
    ∃ N, x ∉ row A N ∧ Avoids q A x N ∧ missedPoints A x \ Y q A ⊆ row A N := by
  have each : ∀ j ∈ col A x ∩ cleanLines q A,
      ∃ l ∈ avoidLines A j, missedPoints A x \ Y q A ⊆ row A l := by
    intro j hj
    obtain ⟨hx, hc⟩ := Finset.mem_inter.mp hj
    obtain ⟨hdeg, hJ⟩ := mem_cleanLines.mp hc
    obtain ⟨hu, hsub⟩ := CleanMate hf hb hdeg hJ
    obtain ⟨l, hl⟩ := hu.exists
    refine ⟨l, hl, ?_⟩
    intro p hp
    obtain ⟨hmiss, hfull⟩ := Finset.mem_sdiff.mp hp
    exact hsub l hl x (mem_row.mpr (mem_col.mp hx)) p (mem_missedPoints.mp hmiss)
      (v_eq_zero_iff.mp (hb.v_eq_zero hfull))
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hk
  obtain ⟨N, hN, hsub⟩ := each j hj
  refine ⟨N, Finset.disjoint_left.mp (mem_avoidLines.mp hN).2
    (mem_row.mpr (mem_col.mp (Finset.mem_inter.mp hj).1)), ?_, hsub⟩
  intro j' hj'
  obtain ⟨l, hl, hsub'⟩ := each j' hj'
  have heq : l = N := by
    by_contra hne
    have hle := (Finset.card_le_card (Finset.subset_inter hsub' hsub)).trans (hf l N hne)
    omega
  exact heq ▸ avoidLines_symm hl

/-- Each clean line in the pencil contains a point missed by w. Since x is not
one of these points, distinct lines account for distinct misses. -/
theorem K_le (hf : Free A) (ha : Avoids q A x N) (hw : w ∈ row A N)
    (hv : v q A w = 0) (hn : ¬ NoJoin A x w) : K q A x ≤ (1 : ℤ) + F q A w := by
  rw [← Noncollinear hf (v_eq_zero_iff.mp hv)]
  apply Int.ofNat_le.mpr
  apply hf.pencil_le Finset.inter_subset_left (fun hx => hn (mem_missedPoints.mp hx).symm)
  intro j hj
  have h := hf.missed_on_avoiding hw (ha hj) (mem_cleanLines.mp (Finset.mem_inter.mp hj).2).1
  rw [hv] at h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (show 0 < (row A j ∩ missedPoints A w).card by omega)
  exact ⟨p, (Finset.mem_inter.mp hp).2, (Finset.mem_inter.mp hp).1⟩

/-- Charge i its full deficit, then one unit per deficient line through x
outside i and the pencil at w. At most one line through x also passes through w. -/
theorem cost (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hx : x ∈ row A i) (hw : w ∉ row A i) :
    F q A w + u q A i + (a q A x : ℤ) ≤ (δ : ℤ) + 2 := by
  have hne : x ≠ w := fun h => hw (h ▸ hx)
  have hsum := hd.sum_u_add_outside hb (insert i (col A w))
  rw [Finset.sum_insert (fun h => hw (mem_row.mpr (mem_col.mp h)))] at hsum
  have hout : (col A x ∩ X q A) \ insert i (col A w) ⊆ X q A \ insert i (col A w) := by
    intro j hj
    obtain ⟨hmem, hn⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hmem).2, hn⟩
  have hin : (col A x ∩ X q A) ∩ insert i (col A w) ⊆ insert i (col A x ∩ col A w) := by
    intro j hj
    obtain ⟨hmem, h⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_insert.mpr ((Finset.mem_insert.mp h).imp_right fun hw' =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hmem).1, hw'⟩)
  have := Finset.card_le_card hout
  have := (Finset.card_le_card hin).trans (Finset.card_insert_le _ _)
  have := free_iff_cols.mp hf x w hne
  have := Finset.card_sdiff_add_card_inter (col A x ∩ X q A) (insert i (col A w))
  unfold F a
  omega

/-- Distinct points on a deficient line give disjoint clean pencils. If both
avoid the same full line, its avoidance count bounds their combined size. -/
theorem two_pencils (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hi : i ∈ X q A) (hx : x ∈ row A i) (hy : y ∈ row A i) (hne : x ≠ y)
    (hax : Avoids q A x N) (hay : Avoids q A y N) (hn : u q A N = 0) :
    K q A x + K q A y ≤ 1 + δ := by
  have hdis : Disjoint (col A x ∩ cleanLines q A) (col A y ∩ cleanLines q A) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨hjx, hc⟩ := Finset.mem_inter.mp hj
    have heq := hf.row_eq hne (mem_col.mp hjx) (mem_col.mp (Finset.mem_inter.mp hj').1)
      (mem_row.mp hx) (mem_row.mp hy)
    have hzero := u_eq_zero_iff.mpr (mem_cleanLines.mp hc).1
    rw [heq] at hzero
    exact (mem_X.mp hi).ne hzero.symm
  have hle := Finset.card_le_card (Finset.union_subset hax hay)
  rw [Finset.card_union_of_disjoint hdis] at hle
  have hcount := Avoidance hf (u_eq_zero_iff.mp hn)
  have hsum := hd.sum_v_add_outside hb (row A N)
  change E q A N + _ ≤ _ at hsum
  unfold K
  omega

end Grid.Violation
