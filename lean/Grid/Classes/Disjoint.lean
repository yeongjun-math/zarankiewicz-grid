module

public import Grid.Classes.Regular
public import Grid.Classes.Pieces
public import Grid.Classes.EditDegrees
import Grid.Main.Criterion

/-! Soundness and disjointness, before using any reconstruction theorem. -/

@[expose] public section
namespace Grid.Classes

/-- A type III construction with the actual number of selected points.
Both extremes a=1 and a=q−1 are allowed here. -/
def ModifiedAt (q : ℕ) (A : Board (n q)) (a : ℕ) : Prop :=
  ∃ d : Edit q, d.Valid ∧ d.U.card = a ∧ Realizes d.board A

/-- The normalized type III. -/
def ModifiedType (q : ℕ) (A : Board (n q)) : Prop :=
  ∃ a, 1 ≤ a ∧ a ≤ q / 2 ∧ ModifiedAt q A a

variable {q a : ℕ} {A : Board (n q)}

theorem ModifiedAt.result (h : ModifiedAt q A a) (hq : 7 ≤ q) :
    Free A ∧ e A = P q + 3 ∧ Bounded (k q) A ∧ ¬ ∃ B, Completes (k q) A B := by
  obtain ⟨d,hv,_,hr⟩ := h
  exact ⟨hr.free.mpr d.free, hr.marks.trans d.marks, hr.bounded.mpr (d.bounded hv),
    mt hr.completion.mp (d.no_completion hq)⟩

theorem ModifiedType.result (h : ModifiedType q A) (hq : 7 ≤ q) :
    Free A ∧ e A = P q + 3 ∧ Bounded (k q) A ∧ ¬ ∃ B, Completes (k q) A B := by
  obtain ⟨_,_,_,hm⟩ := h
  exact hm.result hq

theorem LongType.no_completion (h : LongType q A) (hq : 7 ≤ q) :
    ¬ ∃ B, Completes (k q) A B := by
  rintro ⟨_,hc⟩
  exact (h.result hq).2.2.2 hc.bounded

/-- All three exclusions hold without assuming the input is already a boundary board. -/
theorem exclusive (hq : 7 ≤ q) (A : Board (n q)) :
    ¬ (RegularType q A ∧ LongType q A) ∧
    ¬ (RegularType q A ∧ ModifiedType q A) ∧
    ¬ (LongType q A ∧ ModifiedType q A) := by
  refine ⟨fun ⟨hr,hl⟩ => hl.no_completion hq (hr.result hq).2.2.exists,
    fun ⟨hr,hm⟩ => (hm.result hq).2.2.2 (hr.result hq).2.2.exists,
    fun ⟨hl,hm⟩ => (hl.result hq).2.2.2 (hm.result hq).2.2.1⟩

/-- Every allowed construction, including arbitrary renumbering or transposition,
is a free boundary board. -/
theorem sound (hq : 7 ≤ q) (h : RegularType q A ∨ LongType q A ∨ ModifiedType q A) :
    Free A ∧ e A = P q + 3 := by
  rcases h with h | h | h
  · exact ⟨(h.result hq).1,(h.result hq).2.1⟩
  · exact ⟨(h.result hq).1,(h.result hq).2.1⟩
  · exact ⟨(h.result hq).1,(h.result hq).2.1⟩

/-- Transport of construction witnesses, even before proving exhaustiveness. -/
theorem dual_types (A : Board (n q)) :
    (RegularType q (transpose A) ↔ RegularType q A) ∧
    (LongType q (transpose A) ↔ LongType q A) ∧
    (ModifiedType q (transpose A) ↔ ModifiedType q A) := by
  have tr (D : Board (n q)) :
      (RegularType q D → RegularType q (transpose D)) ∧
      (LongType q D → LongType q (transpose D)) ∧
      (ModifiedType q D → ModifiedType q (transpose D)) := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨B,E,hf,hr,hs,he,h⟩
      exact ⟨B,E,hf,hr,hs,he,h.dual⟩
    · rintro ⟨C,x,y,U,V,hf,hp,h⟩
      exact ⟨C,x,y,U,V,hf,hp,h.dual⟩
    · rintro ⟨a,ha,hu,d,hv,he,h⟩
      exact ⟨a,ha,hu,d,hv,he,h.dual⟩
  have rev := tr (transpose A)
  rw [transpose_transpose] at rev
  exact ⟨⟨rev.1,(tr A).1⟩,⟨rev.2.1,(tr A).2.1⟩,⟨rev.2.2,(tr A).2.2⟩⟩

theorem renumber_types (A : Board (n q)) (f g : Equiv.Perm (Fin (n q))) :
    (RegularType q (reindex f g A) ↔ RegularType q A) ∧
    (LongType q (reindex f g A) ↔ LongType q A) ∧
    (ModifiedType q (reindex f g A) ↔ ModifiedType q A) := by
  have tr (D : Board (n q)) (u v : Equiv.Perm (Fin (n q))) :
      (RegularType q D → RegularType q (reindex u v D)) ∧
      (LongType q D → LongType q (reindex u v D)) ∧
      (ModifiedType q D → ModifiedType q (reindex u v D)) := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨B,E,hf,hr,hs,he,h⟩
      exact ⟨B,E,hf,hr,hs,he,h.renumber u v⟩
    · rintro ⟨C,x,y,U,V,hf,hp,h⟩
      exact ⟨C,x,y,U,V,hf,hp,h.renumber u v⟩
    · rintro ⟨a,ha,hu,d,hv,he,h⟩
      exact ⟨a,ha,hu,d,hv,he,h.renumber u v⟩
  have rev := tr (reindex f g A) f.symm g.symm
  rw [reindex_symm] at rev
  exact ⟨⟨rev.1,(tr A f g).1⟩,⟨rev.2.1,(tr A f g).2.1⟩,⟨rev.2.2,(tr A f g).2.2⟩⟩

end Grid.Classes
