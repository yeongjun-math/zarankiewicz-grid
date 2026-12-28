module

public import Grid.Paths.Basic
public import Grid.Plane.Reindex

/-! Equality of *all* incidences, allowing arbitrary independent numberings and a duality.
The model can use different types of lines and points. -/

@[expose] public section
namespace Grid.Classes

variable {I J I' J' K T : Type} {m b : ℕ}

/-- An incidence-preserving enumeration in the forward direction. -/
theorem reindex_eq_iff (f : I ≃ I') (g : J ≃ J') (D : Inc I J) (A : Inc I' J') :
    reindex f g D = A ↔ ∀ i p, ((i,p) ∈ D ↔ (f i,g p) ∈ A) := by
  constructor
  · rintro rfl i p
    exact (mem_reindex f g D i p).symm
  · intro h
    apply Finset.ext
    rintro ⟨j,r⟩
    obtain ⟨i,rfl⟩ := f.surjective j
    obtain ⟨p,rfl⟩ := g.surjective r
    rw [mem_reindex, h]

theorem reindex_trans (f : I ≃ I') (g : J ≃ J') (u : I' ≃ K) (v : J' ≃ T) (D : Inc I J) :
    reindex u v (reindex f g D) = reindex (f.trans u) (g.trans v) D := by
  apply (reindex_eq_iff _ _ _ _).mpr
  intro j r
  obtain ⟨i,rfl⟩ := f.surjective j
  obtain ⟨p,rfl⟩ := g.surjective r
  rw [mem_reindex]
  exact (mem_reindex _ _ D i p).symm

theorem transpose_reindex (f : I ≃ I') (g : J ≃ J') (D : Inc I J) :
    transpose (reindex f g D) = reindex g f (transpose D) := by
  symm
  apply (reindex_eq_iff _ _ _ _).mpr
  simp

/-- A model is realized on A up to independent bijections and optional transposition. -/
def Realizes (D : Inc I J) (A : Board m) : Prop :=
  ∃ (f : I ≃ Fin m) (g : J ≃ Fin m), A = reindex f g D ∨ A = transpose (reindex f g D)

namespace Realizes
variable {D : Inc I J} {A : Board m}

theorem refl (A : Board m) : Realizes A A :=
  ⟨.refl _, .refl _, .inl ((reindex_eq_iff _ _ _ _).mpr fun _ _ => Iff.rfl).symm⟩

theorem dual (h : Realizes D A) : Realizes D (transpose A) := by
  obtain ⟨f,g,h | h⟩ := h
  · exact ⟨f,g,.inr (congrArg transpose h)⟩
  · exact ⟨f,g,.inl ((congrArg transpose h).trans (transpose_transpose _))⟩

theorem renumber (h : Realizes D A) (u v : Equiv.Perm (Fin m)) :
    Realizes D (reindex u v A) := by
  obtain ⟨f,g,rfl | rfl⟩ := h
  · exact ⟨f.trans u,g.trans v,.inl (reindex_trans _ _ _ _ _)⟩
  · refine ⟨f.trans v,g.trans u,.inr ?_⟩
    rw [← reindex_trans, transpose_reindex v u]

/-- Change the coordinates of the model before enumerating it. -/
theorem of_reindex {f : I ≃ I'} {g : J ≃ J'} (h : Realizes (reindex f g D) A) :
    Realizes D A := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨f.trans u, g.trans v, ?_⟩
  rwa [← reindex_trans]

theorem marks (h : Realizes D A) : e A = e D := by
  obtain ⟨_,_,rfl | rfl⟩ := h <;> simp

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] in
theorem free (h : Realizes D A) : Free A ↔ Free D := by
  obtain ⟨_,_,rfl | rfl⟩ := h <;> simp only [free_transpose_iff, free_reindex_iff]

theorem bounded (h : Realizes D A) : Bounded b A ↔ Bounded b D := by
  obtain ⟨_,_,rfl | rfl⟩ := h <;> simp only [bounded_transpose_iff, bounded_reindex_iff]

theorem completion (h : Realizes D A) :
    (∃ B, Completes b A B) ↔ ∃ B, Completes b D B := by
  obtain ⟨f,g,rfl | rfl⟩ := h
  · exact Reindex f g D
  · rw [← Reindex f g D]
    exact ⟨fun ⟨B,hB⟩ => ⟨transpose B, by simpa using hB.transpose⟩,
      fun ⟨B,hB⟩ => ⟨_,hB.transpose⟩⟩

/-- The degree functions are carried along the *same* two bijections as the cells. -/
theorem degrees (h : Realizes D A) :
    ∃ (f : I ≃ Fin m) (g : J ≃ Fin m),
      ((∀ i p, (i,p) ∈ D ↔ (f i,g p) ∈ A) ∧
       (∀ i, rowDeg A (f i) = rowDeg D i) ∧ (∀ p, colDeg A (g p) = colDeg D p)) ∨
      ((∀ i p, (i,p) ∈ D ↔ (g p,f i) ∈ A) ∧
       (∀ i, colDeg A (f i) = rowDeg D i) ∧ (∀ p, rowDeg A (g p) = colDeg D p)) := by
  obtain ⟨f,g,rfl | rfl⟩ := h
  · exact ⟨f,g,.inl (by simp)⟩
  · exact ⟨f,g,.inr (by simp)⟩

end Realizes
end Grid.Classes
