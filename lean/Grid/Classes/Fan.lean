module

public import Grid.Classes.Transport
public import Grid.Long.Count
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-! Adjoining the incident pairs (D_h,x_h), together with L and T.
The number of labels is arbitrary. The same coordinates describe the plane before
splitting and the n-board afterwards. No condition says the pieces must be nonempty. -/

@[expose] public section
namespace Grid.Classes
open Finset Sum Long

abbrev Axis (X H : Type) := X ⊕ Option H

variable {X H J : Type} [Fintype X] [Fintype H]

/-- The two partitions may use empty fibers. Each is separated on the opposite
neighborhoods and the blocks paired by the labels have no edges. -/
structure Fits (C : Inc X X) (x y : X → H) : Prop where
  rows : ∀ a b p, (a,p) ∈ C → (b,p) ∈ C → x a = x b → a = b
  cols : ∀ a p r, (a,p) ∈ C → (a,r) ∈ C → y p = y r → p = r
  gap : ∀ a p, (a,p) ∈ C → x a ≠ y p

variable (C : Inc X X) (x y : X → H)

/-- The last row and column have label inr none. The h-th pair has label
inr (some h). The old square occupies the inl-by-inl block. -/
def FanCell : Axis X H → Axis X H → Prop
  | inl a, inl p => (a,p) ∈ C
  | inl a, inr j => j = some (x a)
  | inr i, inl p => i = some (y p)
  | inr none, inr j => j ≠ none
  | inr (some i), inr j => j = none ∨ j = some i

noncomputable def fan : Inc (Axis X H) (Axis X H) := by
  classical
  exact univ.filter fun z => FanCell C x y z.1 z.2

@[simp] theorem mem_fan {a p} : (a,p) ∈ fan C x y ↔ FanCell C x y a p := by
  simp [fan]

theorem transpose_fan : transpose (fan C x y) = fan (transpose C) y x := by
  apply Finset.ext
  rintro ⟨(a | _ | i), (p | _ | j)⟩ <;> simp [FanCell, eq_comm]

theorem fan_relabel [Fintype J] (u : H ≃ J) :
    let v := Equiv.sumCongr (Equiv.refl X) (Equiv.optionCongr u)
    reindex v v (fan C x y) = fan C (u ∘ x) (u ∘ y) := by
  apply (reindex_eq_iff _ _ _ _).mpr
  rintro (a | _ | i) (p | _ | j) <;> simp [FanCell, Equiv.optionCongr]

variable [DecidableEq X] [DecidableEq H]

/-- Ordinary, last, and paired rows, respectively. -/
theorem fan_row_old (a : X) : rowDeg (fan C x y) (inl a) = rowDeg C a + 1 := by
  have he : row (fan C x y) (inl a) = (row C a).disjSum {some (x a)} := by
    ext p
    cases p <;> simp [FanCell]
  rw [rowDeg, he, card_disjSum, card_singleton, rowDeg]

theorem fan_row_last : rowDeg (fan C x y) (inr none) = Fintype.card H := by
  have he : row (fan C x y) (inr none) =
      (∅ : Finset X).disjSum (univ.map Function.Embedding.some) := by
    ext p
    rcases p with (p | _ | i) <;> simp [FanCell, mem_map]
  rw [rowDeg, he, card_disjSum, card_empty, zero_add, card_map, card_univ]

theorem fan_row_pair (i : H) :
    rowDeg (fan C x y) (inr (some i)) = (fiber y i).card + 2 := by
  have he : row (fan C x y) (inr (some i)) =
      (fiber y i).disjSum {none, some i} := by
    ext p
    cases p <;> simp [FanCell, eq_comm]
  rw [rowDeg, he, card_disjSum, card_pair (by simp)]

theorem fan_col_old (p : X) : colDeg (fan C x y) (inl p) = colDeg C p + 1 := by
  rw [← rowDeg_transpose, transpose_fan, fan_row_old, rowDeg_transpose]

theorem fan_col_last : colDeg (fan C x y) (inr none) = Fintype.card H := by
  rw [← rowDeg_transpose, transpose_fan, fan_row_last]

theorem fan_col_pair (i : H) :
    colDeg (fan C x y) (inr (some i)) = (fiber x i).card + 2 := by
  rw [← rowDeg_transpose, transpose_fan, fan_row_pair]

theorem fan_marks :
    e (fan C x y) = e C + 2 * Fintype.card X + 3 * Fintype.card H := by
  have hy : ∑ i, (fiber y i).card = Fintype.card X :=
    (card_eq_sum_card_fiberwise (f := y) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)).symm.trans card_univ
  rw [← rowSum_eq_e, rowSum, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [fan_row_old, fan_row_last, fan_row_pair, sum_add_distrib, hy,
    sum_const, card_univ, Nat.nsmul_eq_mul]
  rw [← rowSum, rowSum_eq_e]
  omega

variable {C x y}

/-- All three compatibility conditions are necessary. -/
theorem fits_of_free_fan (hf : Free (fan C x y)) : Fits C x y := by
  constructor
  · intro a b p ha hb h
    have e := hf.row_eq (show (inl p : Axis X H) ≠ inr (some (x b)) by simp)
      (i := inl a) (j := inl b) (by simpa [FanCell] using ha) (by simp [FanCell,h])
      (by simpa [FanCell] using hb) (by simp [FanCell])
    exact inl.inj e
  · intro a p r hp hr h
    have e := hf.col_eq (show (inl a : Axis X H) ≠ inr (some (y r)) by simp)
      (p := inl p) (r := inl r) (by simpa [FanCell] using hp) (by simp [FanCell,h])
      (by simpa [FanCell] using hr) (by simp [FanCell])
    exact inl.inj e
  · intro a p hp h
    have e := hf.col_eq (show (inl a : Axis X H) ≠ inr (some (y p)) by simp)
      (p := inl p) (r := inr (some (x a))) (by simpa [FanCell] using hp)
      (by simp [FanCell]) (by simp [FanCell]) (by simp [FanCell,h])
    contradiction

theorem free_core_of_fan (hf : Free (fan C x y)) : Free C := by
  apply free_iff_no_rectangle.mpr
  intro a b p r hab hpr ha hb hc hd
  apply free_iff_no_rectangle.mp hf (i := inl a) (j := inl b) (p := inl p) (r := inl r)
  all_goals simp_all only [mem_fan, FanCell, ne_eq, inl.injEq, not_false_eq_true]

/-- Check the four possible types of a pair of rows. -/
theorem Fits.free_fan (h : Fits C x y) (hf : Free C) : Free (fan C x y) := by
  have last (a : Axis X H) (hne : a ≠ inr none) :
      (row (fan C x y) a ∩ row (fan C x y) (inr none)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    rintro (p | _ | i) (r | _ | j) hp hr <;> simp [FanCell] at hp hr ⊢
    rcases a with (b | _ | l) <;> simp at hp hr hne
    all_goals exact hp.trans hr.symm
  have mixed (a : X) (i : H) :
      (row (fan C x y) (inl a) ∩ row (fan C x y) (inr (some i))).card ≤ 1 := by
    apply card_le_one_iff.mpr
    rintro (p | _ | j) (r | _ | l) hp hr <;> simp [FanCell] at hp hr ⊢
    · exact h.cols a p r hp.1 hr.1 (hp.2.symm.trans hr.2)
    · exact (h.gap a p hp.1 (hr.1.symm.trans (hr.2.trans hp.2))).elim
    · exact (h.gap a r hr.1 (hp.1.symm.trans (hp.2.trans hr.2))).elim
    · exact hp.1.trans hr.1.symm
  intro a b hab
  rcases a with (a | _ | i)
  · rcases b with (b | _ | j)
    · have hn : a ≠ b := fun e => hab (congrArg inl e)
      apply card_le_one_iff.mpr
      rintro (p | i) (r | j) hp hr <;> simp [FanCell] at hp hr ⊢
      · exact hf.col_eq hn hp.1 hp.2 hr.1 hr.2
      · exact hn (h.rows a b p hp.1 hp.2 (Option.some.inj (hr.1.symm.trans hr.2)))
      · exact hn (h.rows a b r hr.1 hr.2 (Option.some.inj (hp.1.symm.trans hp.2)))
      · exact hp.1.trans hr.1.symm
    · exact last _ hab
    · exact mixed a j
  · rw [inter_comm]
    exact last _ hab.symm
  · rcases b with (b | _ | j)
    · rw [inter_comm]
      exact mixed b i
    · exact last _ hab
    · apply card_le_one_iff_subset_singleton.mpr
      refine ⟨inr none, ?_⟩
      rintro (p | _ | l) hp <;> simp [FanCell] at hp ⊢
      · exact hab (by rw [hp.1,hp.2])
      · exact hab (by rw [← hp.1,← hp.2])

theorem free_fan_iff : Free (fan C x y) ↔ Free C ∧ Fits C x y :=
  ⟨fun h => ⟨free_core_of_fan h, fits_of_free_fan h⟩, fun h => h.2.free_fan h.1⟩

end Grid.Classes
