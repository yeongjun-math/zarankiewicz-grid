module

public import Grid.Core.Path
public import Grid.Paths.Basic

/-! Empty cells, insertion, and saturation. -/

public section

namespace Grid

variable {I C : Type} {A B : Inc I C} {i y : I} {p z : C}

@[simp] theorem path_transpose_iff : Path (transpose A) p i z y ↔ Path A i p y z := by
  simp only [Path, mem_transpose, and_comm, and_left_comm]

/-- Inclusion preserves a path as long as its missing corner stays empty. -/
theorem Path.mono (h : Path A i p y z) (hAB : A ⊆ B) (hB : (i, p) ∉ B) :
    Path B i p y z := by
  obtain ⟨_, hy, hz, hiz, hyz, hyp⟩ := h
  exact ⟨hB, hy, hz, hAB hiz, hAB hyz, hAB hyp⟩

variable [DecidableEq I] [DecidableEq C] [Fintype C]

/-- The missing corner of a path stays empty in every free extension. -/
theorem Path.notMem_of_free (h : Path A i p y z) (hAB : A ⊆ B) (hf : Free B) :
    (i, p) ∉ B := by
  obtain ⟨_, hy, hz, hi, hym, hyp⟩ := h
  exact fun hip => free_iff_no_rectangle.mp hf hy hz (hAB hym) (hAB hyp) (hAB hi) hip

variable [Fintype I]

@[simp] theorem mem_paths {w : I × C} : w ∈ paths A i p ↔ Path A i p w.1 w.2 := by
  simp [paths]

@[simp] theorem mem_Z : (i, p) ∈ Z A ↔ (i, p) ∉ A ∧ kappa A i p = 0 := by
  simp [Z]

@[simp] theorem kappa_transpose (A : Inc I C) (i : I) (p : C) :
    kappa (transpose A) p i = kappa A i p := by
  have he : paths (transpose A) p i = transpose (paths A i p) := by
    apply Finset.ext
    rintro ⟨z, y⟩
    simp
  rw [kappa, he]
  exact e_transpose _

theorem kappa_pos_iff : 0 < kappa A i p ↔ ∃ y z, Path A i p y z := by
  rw [kappa, Finset.card_pos]
  constructor
  · rintro ⟨⟨y, z⟩, h⟩
    exact ⟨y, z, mem_paths.mp h⟩
  · rintro ⟨y, z, h⟩
    exact ⟨(y, z), mem_paths.mpr h⟩

theorem kappa_eq_zero_iff : kappa A i p = 0 ↔ ∀ y z, ¬ Path A i p y z := by
  rw [← Nat.le_zero, ← Nat.not_lt, kappa_pos_iff]
  simp only [not_exists]

theorem Path.eq_of_kappa_eq_one {y' : I} {z' : C} (h : Path A i p y z)
    (h' : Path A i p y' z') (hk : kappa A i p = 1) : (y, z) = (y', z') := by
  apply (Finset.card_le_one_iff (s := paths A i p)).mp (le_of_eq hk)
  · exact mem_paths.mpr h
  · exact mem_paths.mpr h'

/-- Every new rectangle would have to use the inserted mark in one of its four corners. -/
theorem Free.insert_iff (hf : Free A) (he : (i, p) ∉ A) :
    Free (insert (i, p) A) ↔ kappa A i p = 0 := by
  rw [kappa_eq_zero_iff]
  constructor
  · intro h y z hp
    exact hp.notMem_of_free (Finset.subset_insert _ _) h (Finset.mem_insert_self _ _)
  · intro h
    have corner : ∀ ⦃j l : I⦄ ⦃a b : C⦄, j ≠ l → a ≠ b → (j, a) = (i, p) →
        (j, b) ∈ insert (i, p) A → (l, a) ∈ insert (i, p) A →
        (l, b) ∈ insert (i, p) A → False := by
      intro j l a b hjl hab heq hjb hla hlb
      cases heq
      simp only [Finset.mem_insert, Prod.mk.injEq, hjl.symm, hab.symm, and_false,
        false_and, false_or] at hjb hla hlb
      exact h l b ⟨he, hjl.symm, hab.symm, hjb, hlb, hla⟩
    apply free_iff_no_rectangle.mpr
    intro j l a b hjl hab hja hjb hla hlb
    rcases Finset.mem_insert.mp hja with eq | ja
    · exact corner hjl hab eq hjb hla hlb
    rcases Finset.mem_insert.mp hjb with eq | jb
    · exact corner hjl hab.symm eq hja hlb hla
    rcases Finset.mem_insert.mp hla with eq | la
    · exact corner hjl.symm hab eq hlb hja hjb
    rcases Finset.mem_insert.mp hlb with eq | lb
    · exact corner hjl.symm hab.symm eq hla hjb hja
    exact free_iff_no_rectangle.mp hf hjl hab ja jb la lb

theorem Free.saturated_iff (hf : Free A) :
    Saturated A ↔ ∀ i p, (i, p) ∉ A → 0 < kappa A i p := by
  constructor
  · intro h i p he
    exact Nat.pos_of_ne_zero fun hk => h (i, p) he ((hf.insert_iff he).mpr hk)
  · rintro h ⟨i, p⟩ he hi
    exact (Nat.ne_of_gt (h i p he)) ((hf.insert_iff he).mp hi)

end Grid
