module

public import Grid.Core.Split
public import Grid.Paths.Disjoint

/-! Count the other points seen from a given point, then restrict to one row. -/

@[expose] public section

namespace Grid

section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
variable {A : Inc I C} {i : I} {p z : C}

/-- Other points not joined to p by a row. -/
def missedPoints (A : Inc I C) (p : C) : Finset C :=
  Finset.univ.erase p \ (col A p).biUnion (fun y => (row A y).erase p)

@[simp] theorem mem_missedPoints : z ∈ missedPoints A p ↔ NoJoin A p z := by
  simp only [missedPoints, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_biUnion, mem_col, mem_row, NoJoin]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨hne.symm, fun y hyp hyz => h ⟨y, hyp, hne, hyz⟩⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rintro ⟨y, hyp, _, hyz⟩
    exact h y hyp hyz

/-- Rows through p are disjoint away from p. Count all other points, including
the ones missed by every such row. No degree assumption is needed here. -/
theorem Free.card_missedPoints_add (hf : Free A) (p : C) :
    (missedPoints A p).card + (∑ y ∈ col A p, (rowDeg A y - 1)) = Fintype.card C - 1 := by
  let parts := fun y => (row A y).erase p
  have hd : (col A p : Set I).PairwiseDisjoint parts := by
    intro y hy y' hy' hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hzp, hyz⟩ := Finset.mem_erase.mp hz
    exact hzp (hf.col_eq hne (mem_row.mp hyz) (mem_row.mp (Finset.mem_erase.mp hz').2)
      (mem_col.mp hy) (mem_col.mp hy'))
  have hsub : (col A p).biUnion parts ⊆ Finset.univ.erase p := by
    intro z hz
    obtain ⟨y, _, hyz⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyz).1, Finset.mem_univ _⟩
  have hcount : ((col A p).biUnion parts).card = ∑ y ∈ col A p, (rowDeg A y - 1) := by
    rw [Finset.card_biUnion hd]
    apply Finset.sum_congr rfl
    intro y hy
    exact Finset.card_erase_of_mem (mem_row.mpr (mem_col.mp hy))
  rw [← hcount, missedPoints, Finset.card_sdiff_add_card_eq_card hsub,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- The intermediate column gives a bijection to the points on i joined to p. -/
theorem Free.kappa_add_card_missed (hf : Free A) (he : (i, p) ∉ A) :
    kappa A i p + (row A i ∩ missedPoints A p).card = rowDeg A i := by
  have hbij : (paths A i p).card = (row A i \ missedPoints A p).card := by
    apply Finset.card_bij (fun w _ => w.2)
    · rintro ⟨y, z⟩ hw
      obtain ⟨_, _, _, hiz, hyz, hyp⟩ := mem_paths.mp hw
      exact Finset.mem_sdiff.mpr ⟨mem_row.mpr hiz, fun hm =>
        (mem_missedPoints.mp hm).2 y hyp hyz⟩
    · rintro ⟨y, z⟩ hw ⟨y', z'⟩ hw' heq
      change z = z' at heq
      subst z'
      obtain ⟨_, _, hzp, _, hyz, hyp⟩ := mem_paths.mp hw
      obtain ⟨_, _, _, _, hyz', hyp'⟩ := mem_paths.mp hw'
      exact Prod.ext (hf.row_eq hzp hyz hyp hyz' hyp') rfl
    · intro z hz
      obtain ⟨hiz, hm⟩ := Finset.mem_sdiff.mp hz
      have ht := mem_row.mp hiz
      have hzp : z ≠ p := by
        rintro rfl
        exact he ht
      have hj : ∃ y, (y, p) ∈ A ∧ (y, z) ∈ A := by
        by_contra hn
        exact hm (mem_missedPoints.mpr ⟨hzp.symm, fun y hyp hyz => hn ⟨y, hyp, hyz⟩⟩)
      obtain ⟨y, hyp, hyz⟩ := hj
      have hy : y ≠ i := by
        rintro rfl
        exact he hyp
      exact ⟨(y, z), mem_paths.mpr ⟨he, hy, hzp, ht, hyz, hyp⟩, rfl⟩
  rw [kappa, hbij, Finset.card_sdiff_add_card_inter]
  rfl

end

variable {q : ℕ} {A : Board (n q)}

/-- On the regular board there are k(k−1) points joined to p out of n−1. -/
theorem Regular.card_missedPoints (hr : Regular (k q) A) (hf : Free A) (p : Fin (n q)) :
    (missedPoints A p).card = 1 := by
  have h := hf.card_missedPoints_add p
  have hc : (col A p).card = k q := hr.2 p
  simp only [hr.1, Finset.sum_const, Nat.nsmul_eq_mul, hc, Fintype.card_fin] at h
  have hs : n q - 1 = 1 + k q * (k q - 1) := by
    simp only [k, n, N, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.pow_succ,
      Nat.pow_zero]
    exact Nat.add_comm _ _
  exact Nat.add_right_cancel (h.trans hs)

theorem Regular.existsUnique_noJoin (hr : Regular (k q) A) (hf : Free A) (p : Fin (n q)) :
    ∃! z, NoJoin A p z := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hr.card_missedPoints hf p)
  simp only [← mem_missedPoints, hz, Finset.mem_singleton]
  exact ⟨z, rfl, fun _ h => h⟩

/-- Every empty cell of a free regular n-board has at least k−1 paths.
Their triples of marks are pairwise disjoint. -/
theorem Paths (hf : Free A) (hr : Regular (k q) A) {i p : Fin (n q)} (he : (i, p) ∉ A) :
    k q - 1 ≤ kappa A i p ∧
      (paths A i p : Set (Fin (n q) × Fin (n q))).PairwiseDisjoint (pathMarks i p) := by
  refine ⟨?_, hf.paths_pairwiseDisjoint i p⟩
  have h := hf.kappa_add_card_missed he
  rw [hr.1 i] at h
  have hm : (row A i ∩ missedPoints A p).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (hr.card_missedPoints hf p)
  omega

end Grid
