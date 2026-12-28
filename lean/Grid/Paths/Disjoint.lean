module

public import Grid.Paths.Insertion

/-! Disjointness at a fixed empty cell and the cost of creating paths. -/

@[expose] public section

namespace Grid

variable {I C : Type} [DecidableEq I] [DecidableEq C]
variable {A B : Inc I C} {i : I} {p : C}

/-- The three occupied corners for a path indexed by the opposite corner. -/
def pathMarks (i : I) (p : C) (w : I × C) : Inc I C :=
  {(i, w.2), w, (w.1, p)}

theorem path_iff_marks {y : I} {z : C} :
    Path A i p y z ↔ (i, p) ∉ A ∧ y ≠ i ∧ z ≠ p ∧ pathMarks i p (y, z) ⊆ A := by
  simp only [Path, pathMarks, Finset.insert_subset_iff, Finset.singleton_subset_iff]

variable [Fintype C]

/-- Distinct paths have different intermediate rows and different intermediate columns. -/
theorem Free.pathMarks_disjoint (hf : Free A) {y y' : I} {z z' : C}
    (h : Path A i p y z) (h' : Path A i p y' z') (hne : (y, z) ≠ (y', z')) :
    Disjoint (pathMarks i p (y, z)) (pathMarks i p (y', z')) := by
  obtain ⟨_, hy, hz, hiz, hyz, hyp⟩ := h
  obtain ⟨_, hy', _, hiz', hyz', hyp'⟩ := h'
  have hyy : y ≠ y' := by
    rintro rfl
    exact hne (Prod.ext rfl (hf.col_eq hy hyz hiz hyz' hiz'))
  have hzz : z ≠ z' := by
    rintro rfl
    exact hyy (hf.row_eq hz hyz hyp hyz' hyp')
  simp [pathMarks, hyy.symm, hzz.symm, hy.symm, hy']

variable [Fintype I]

theorem Free.paths_pairwiseDisjoint (hf : Free A) (i : I) (p : C) :
    (paths A i p : Set (I × C)).PairwiseDisjoint (pathMarks i p) := by
  rintro ⟨y, z⟩ h ⟨y', z'⟩ h' hne
  exact hf.pathMarks_disjoint (mem_paths.mp h) (mem_paths.mp h') hne

/-- Charge each new path to one of its new marks. Pairwise disjointness in the
final array makes this assignment injective, independently of the insertion order. -/
theorem kappa_le_add_card_sdiff (hAB : A ⊆ B) (hf : Free B) (he : (i, p) ∉ B) :
    kappa B i p ≤ kappa A i p + (B \ A).card := by
  let newPaths := paths B i p \ paths A i p
  have missing (w : ↥newPaths) : ∃ x : ↥(B \ A), x.val ∈ pathMarks i p w.val := by
    rcases w with ⟨⟨y, z⟩, hw⟩
    obtain ⟨hb, ha⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨_, hy, hz, hm⟩ := path_iff_marks.mp (mem_paths.mp hb)
    have hn : ¬ pathMarks i p (y, z) ⊆ A := by
      intro hs
      exact ha (mem_paths.mpr (path_iff_marks.mpr ⟨fun h => he (hAB h), hy, hz, hs⟩))
    obtain ⟨x, hx, hxa⟩ := Finset.not_subset.mp hn
    exact ⟨⟨x, Finset.mem_sdiff.mpr ⟨hm hx, hxa⟩⟩, hx⟩
  let charge (w : ↥newPaths) := Classical.choose (missing w)
  have hcharge (w : ↥newPaths) : (charge w).val ∈ pathMarks i p w.val :=
    Classical.choose_spec (missing w)
  have hinj : Function.Injective charge := by
    intro w w' eq
    apply Subtype.ext
    by_contra hne
    have hd := hf.paths_pairwiseDisjoint i p (Finset.mem_sdiff.mp w.property).1
      (Finset.mem_sdiff.mp w'.property).1 hne
    exact Finset.disjoint_left.mp hd (hcharge w) (eq.symm ▸ hcharge w')
  have hle : newPaths.card ≤ (B \ A).card := Finset.card_le_card_of_injective hinj
  have hsub : paths A i p ⊆ paths B i p :=
    fun _ h => mem_paths.mpr ((mem_paths.mp h).mono hAB he)
  have hsum : newPaths.card + kappa A i p = kappa B i p :=
    Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- A single path immediately after exchange and at most δ later insertions (S07). -/
theorem kappa_le_one_add {δ : ℕ} (hAB : A ⊆ B) (hf : Free B) (he : (i, p) ∉ B)
    (hone : kappa A i p = 1) (hδ : (B \ A).card ≤ δ) : kappa B i p ≤ 1 + δ := by
  have h := kappa_le_add_card_sdiff hAB hf he
  omega

end Grid
