module

public import Grid.Classes.Edit
import Mathlib.Data.Fintype.BigOperators

/-! Type III degree counts before any relabeling. Only L,I and B,p can be deficient. -/

public section
namespace Grid.Classes.Edit
open Finset

variable {q : ℕ} (d : Edit q)

theorem new_row : rowDeg d.board none = d.U.card + 2 := by
  have he : row d.board none = (insert d.B (insert d.c d.U)).map Function.Embedding.some := by
    ext x
    cases x <;> simp [Cell,mem_map]
  rw [rowDeg, he, card_map, card_insert_of_notMem (by simp [d.BC,d.Bout]),
    card_insert_of_notMem d.omitC]

theorem old_line : rowDeg d.board (some d.L) + d.U.card = k q + 1 := by
  have he : row d.board (some d.L) =
      insert none ((row d.base d.L \ d.U).map Function.Embedding.some) := by
    ext x
    cases x <;> simp [Cell,mem_map,d.Lout,d.LH]
  have hc := card_sdiff_add_card_eq_card d.subU
  rw [← rowDeg, d.plane.1.1] at hc
  rw [rowDeg, he, card_insert_of_notMem (by simp [mem_map]), card_map]
  omega

theorem other_row (l : Old q) (hn : l ≠ d.L) : rowDeg d.board (some l) = k q := by
  have keep (z) (hz : (l,z) ∈ d.base) (h : row d.board (some l) =
      insert none (((row d.base l).erase z).map Function.Embedding.some)) :
      rowDeg d.board (some l) = k q := by
    rw [rowDeg, h, card_insert_of_notMem (by simp [mem_map]), card_map,
      card_erase_of_mem (mem_row.mpr hz), ← rowDeg, d.plane.1.1, k, Nat.add_sub_cancel]
  by_cases h : l = d.H
  · subst l
    apply keep d.c d.corner
    ext x
    cases x <;> simp [Cell,mem_map,hn,d.omitH,and_comm]
  by_cases hm : l ∈ d.M
  · apply keep d.B (mem_col.mp (d.subM hm))
    ext x
    cases x <;> simp [Cell,mem_map,hn,h,hm,and_comm]
  have he : row d.board (some l) = (row d.base l).map Function.Embedding.some := by
    ext x
    cases x <;> simp [Cell,mem_map,hn,h,hm]
  rw [rowDeg, he, card_map, ← rowDeg, d.plane.1.1]

theorem new_col_degree : colDeg d.board none = d.U.card + 2 := by
  rw [← rowDeg_transpose, d.transpose_board, d.dual.new_row]
  exact congrArg (· + 2) d.card_pencil

theorem old_point : colDeg d.board (some d.B) + d.U.card = k q + 1 := by
  rw [← rowDeg_transpose, d.transpose_board, ← d.card_pencil]
  exact d.dual.old_line

theorem other_col (x : Old q) (hn : x ≠ d.B) : colDeg d.board (some x) = k q := by
  rw [← rowDeg_transpose, d.transpose_board]
  exact d.dual.other_row x hn

/-- This count also works at the two extreme choices of U before restricting its size. -/
theorem marks : e d.board = P q + 3 := by
  have ht : ∑ l ∈ univ.erase d.L, rowDeg d.board (some l) = (N q - 1) * k q := by
    rw [sum_const_nat (fun l hl => d.other_row l (mem_erase.mp hl).1),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [← rowSum_eq_e, rowSum, Fintype.sum_option, d.new_row,
    ← sum_erase_add _ _ (mem_univ d.L), ht, P]
  have hp : (N q - 1) * k q + k q = k q * N q := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ N q from Nat.succ_pos _), Nat.mul_comm]
  have := d.old_line
  omega

/-- In either orientation the deficits are a−1 at L,B and q−a−1 at I,p.
The formulas are additive so that a zero part remains visible. -/
theorem degrees (hv : d.Valid) :
    rowDeg d.board (some d.L) + (d.U.card - 1) = k q ∧
    colDeg d.board (some d.B) + (d.U.card - 1) = k q ∧
    rowDeg d.board none + (q - d.U.card - 1) = k q ∧
    colDeg d.board none + (q - d.U.card - 1) = k q ∧
    (∀ l, l ≠ d.L → rowDeg d.board (some l) = k q) ∧
    (∀ x, x ≠ d.B → colDeg d.board (some x) = k q) := by
  obtain ⟨hl,hu⟩ := hv
  have h₁ := d.old_line
  have h₂ := d.old_point
  refine ⟨by omega,by omega,?_,?_,d.other_row,d.other_col⟩
  · rw [d.new_row,k]; omega
  · rw [d.new_col_degree,k]; omega

theorem bounded (hv : d.Valid) : Bounded (k q) d.board := by
  obtain ⟨h₁,h₂,h₃,h₄,hr,hc⟩ := d.degrees hv
  constructor
  · rintro (_ | l)
    · omega
    by_cases h : l = d.L
    · subst l; omega
    exact (hr l h).le
  · rintro (_ | x)
    · omega
    by_cases h : x = d.B
    · subst x; omega
    exact (hc x h).le

/-- A completion would have at most four available cells. We use only degree
preservation outside the two rows and columns, not a numerical classification. -/
theorem no_completion (hq : 7 ≤ q) : ¬ ∃ D, Completes (k q) d.board D := by
  rintro ⟨D,hs,_,hr⟩
  have subset : D \ d.board ⊆
      ({none,some d.L} : Finset _) ×ˢ ({none,some d.B} : Finset _) := by
    rintro ⟨l,x⟩ h
    obtain ⟨hd,hn⟩ := mem_sdiff.mp h
    apply mem_product.mpr
    constructor
    · cases l with
      | none => simp
      | some i =>
        by_cases hi : i = d.L
        · simp [hi]
        have he : row d.board (some i) = row D (some i) := by
          apply eq_of_subset_of_card_le (fun _ hy => mem_row.mpr (hs (mem_row.mp hy)))
          exact ((hr.1 _).trans (d.other_row i hi).symm).le
        exact (hn (mem_row.mp (he.symm ▸ mem_row.mpr hd))).elim
    · cases x with
      | none => simp
      | some p =>
        by_cases hp : p = d.B
        · simp [hp]
        have he : col d.board (some p) = col D (some p) := by
          apply eq_of_subset_of_card_le (fun _ hy => mem_col.mpr (hs (mem_col.mp hy)))
          exact ((hr.2 _).trans (d.other_col p hp).symm).le
        exact (hn (mem_col.mp (he.symm ▸ mem_col.mpr hd))).elim
  have hu := card_le_card subset
  rw [card_product,card_pair (by simp),card_pair (by simp)] at hu
  have he : (D \ d.board).card + e d.board = e D := card_sdiff_add_card_eq_card hs
  rw [d.marks,hr.e_eq,Fintype.card_option,Fintype.card_fin,Nat.mul_add,Nat.mul_one,P,k] at he
  omega

end Grid.Classes.Edit
