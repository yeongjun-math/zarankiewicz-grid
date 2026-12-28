module

public import Grid.Classes.RestoreEdit
import Grid.Main.Criterion

/-! Normalize only *after* reconstructing all cells. Taking the complementary
list interchanges the roles of the two rows and of the two points. -/

@[expose] public section
namespace Grid.Classes
open Finset

variable {q a : ℕ} {A : Board (n q)}

namespace Edit
variable (d : Edit q)

/-- The same base plane and c, using the unlisted points on L other than c. -/
def opposite : Edit q where
  base := d.base
  plane := d.plane
  L := d.L
  B := d.B
  c := d.c
  H := d.H
  U := row d.base d.L \ insert d.c d.U
  M := col d.base d.B \ insert d.H d.M
  off := d.off
  onL := d.onL
  onB := d.onB
  corner := d.corner
  subU := sdiff_subset
  subM := sdiff_subset
  omitC := by simp
  omitH := by simp
  trace := by
    intro l x hb hl he
    have eq : l = d.H ↔ x = d.c := by
      constructor
      · rintro rfl
        exact d.plane.free.col_eq d.LH.symm he hl d.corner d.onL
      · rintro rfl
        exact d.plane.free.row_eq d.BC hb he d.onB d.corner
    simp [hb,hl,eq,d.trace l x hb hl he]

theorem opposite_card : d.opposite.U.card = q - d.U.card := by
  have hs : insert d.c d.U ⊆ row d.base d.L := insert_subset_iff.mpr
    ⟨mem_row.mpr d.onL,d.subU⟩
  rw [opposite,card_sdiff_of_subset hs,card_insert_of_notMem d.omitC,← rowDeg,d.plane.1.1,k]
  omega

theorem opposite_valid (hv : d.Valid) : d.opposite.Valid := by
  obtain ⟨hl,hu⟩ := hv
  rw [Valid,opposite_card]
  omega

/-- A single equality of incidence structures, not an equality of degree sequences. -/
theorem swap_board :
    reindex (Equiv.swap none (some d.L)) (Equiv.swap none (some d.B))
      d.opposite.board = d.board := by
  apply (reindex_eq_iff _ _ _ _).mpr
  rintro (_ | l) (_ | x)
  · simp [Cell,d.off]
  · by_cases hb : x = d.B
    · subst x
      simp [Cell,opposite]
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hb])]
    by_cases hc : x = d.c
    · subst x
      simp [Cell,opposite,d.onL,d.omitC,d.LH,d.Lout]
    simp [Cell,opposite,hb,hc,d.LH]
  · by_cases hl : l = d.L
    · subst l
      simp [Cell,opposite]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hl]), Equiv.swap_apply_left]
    by_cases hh : l = d.H
    · subst l
      simp [Cell,opposite,d.onB,d.omitH,d.LH.symm,d.Bout,d.BC]
    simp [Cell,opposite,hl,hh,d.BC]
  · by_cases hl : l = d.L
    · subst l
      by_cases hb : x = d.B
      · subst x
        simp [Cell,opposite,d.off]
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hb])]
      have hx : x ∈ d.U → (d.L,x) ∈ d.base := fun h => mem_row.mp (d.subU h)
      have hon := d.onL
      simp [Cell,opposite,hb,d.LH]
      grind
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hl])]
    by_cases hb : x = d.B
    · subst x
      rw [Equiv.swap_apply_right]
      have hm : l ∈ d.M → (l,d.B) ∈ d.base := fun h => mem_col.mp (d.subM h)
      have hon := d.onB
      simp [Cell,opposite,hl,d.BC]
      grind
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hb])]
    simp [Cell,opposite,hl,hb]

end Edit

theorem ModifiedAt.complement (h : ModifiedAt q A a) : ModifiedAt q A (q - a) := by
  obtain ⟨d,hv,rfl,hr⟩ := h
  refine ⟨d.opposite,d.opposite_valid hv,d.opposite_card,?_⟩
  rw [← d.swap_board] at hr
  exact hr.of_reindex

theorem ModifiedAt.normalize (h : ModifiedAt q A a) :
    ModifiedAt q A (min a (q - a)) ∧ 1 ≤ min a (q - a) ∧ min a (q - a) ≤ q / 2 := by
  have hn : 1 ≤ a ∧ a ≤ q - 1 := by
    obtain ⟨d,hv,rfl,_⟩ := h
    exact hv
  refine ⟨?_,by omega,by omega⟩
  rcases le_total a (q - a) with e | e
  · rwa [min_eq_left e]
  · rw [min_eq_right e]
    exact h.complement

theorem ModifiedAt.normalized (h : ModifiedAt q A a) : ModifiedType q A :=
  ⟨_,h.normalize.2.1,h.normalize.2.2,h.normalize.1⟩

/-- Even when N and p are full, normalize the already reconstructed edit.
There is no second call to the violating-row argument with t=0. -/
theorem Restoration.zero (s : SplitData q A) (hq : 7 ≤ q) (hf : Free A) (hz : s.h = 0) :
    ModifiedAt q A (q - 1) ∧ ModifiedAt q A 1 := by
  have hr := Restoration.raw_zero s hq hf hz
  exact ⟨hr,by simpa only [show q - (q - 1) = 1 by omega] using hr.complement⟩

/-- The two numerical exceptions have R=S, so the given orientation works. -/
theorem ModifiedType.of_failure (hq : 7 ≤ q) (hf : Free A) (he : e A = P q + 3)
    (hb : Bounded (k q) A) (hn : ¬ ∃ B, Completes (k q) A B) : ModifiedType q A := by
  obtain ⟨hd,hx⟩ := hb.exception_of_failure hq hf he.ge hn
  have hrs : S q A ≤ R q A := by
    rcases hx.2 with ⟨hr,hs⟩ | ⟨hr,hs⟩ <;> omega
  have hp : 1 ≤ k q - 3 := by unfold k; omega
  have bad : ¬ Drow q A := fun h =>
    (Drow_iff_not_exception hq hf hb hd hp le_rfl hrs).mp h hx
  obtain ⟨s⟩ := (XShape hq hf hb hd hp le_rfl hrs bad).2
  exact (Restoration.raw s hq hf).normalized

end Grid.Classes
