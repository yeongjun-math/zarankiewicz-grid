module

public import Grid.Paths.Basic
public import Grid.Plane.Regular
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-! Complete the two partitions of the regular square by adding one point
and one line for each class, and one more of each at infinity. -/

public section

namespace Grid.Long

open Finset Sum

variable {q : ℕ} {R C I : Type} [Fintype R] [Fintype C] [Fintype I]
  [DecidableEq R] [DecidableEq C] [DecidableEq I]

section
variable (A : Inc R C) (x : R → I) (y : C → I)

/-- On either axis, `inl` is old, `inr (some i)` corresponds to class `i`,
and `inr none` is the last new object. -/
private def line : R ⊕ Option I → Finset (C ⊕ Option I)
  | inl a => (row A a).disjSum {some (x a)}
  | inr (some i) => (univ.filter fun p => y p = i).disjSum {none, some i}
  | inr none => (∅ : Finset C).disjSum (univ.map Function.Embedding.some)

private def enlarged : Inc (R ⊕ Option I) (C ⊕ Option I) :=
  univ.filter fun z => z.2 ∈ line A x y z.1

private theorem row_enlarged (a : R ⊕ Option I) :
    row (enlarged A x y) a = line A x y a := by
  apply Finset.ext
  intro p
  simp [enlarged]

private theorem col_enlarged (p : C ⊕ Option I) :
    col (enlarged A x y) p = line (transpose A) y x p := by
  apply Finset.ext
  rintro (a | _ | i) <;> rcases p with (p | _ | j) <;>
    simp [enlarged, line, mem_map, eq_comm]

omit [Fintype R] in
private theorem card_line (hq : 7 ≤ q) (hI : Fintype.card I = k q)
    (hr : ∀ a, (row A a).card = q) (hy : ∀ i, (univ.filter fun p => y p = i).card = q - 1) :
    ∀ a, (line A x y a).card = k q := by
  rintro (a | _ | i)
  · simp [line, hr, k]
  · simp [line, hI]
  · simp [line, hy, k]
    omega

end

private theorem free_enlarged {A : Inc R C} (hf : Free A) (x : R → I) (y : C → I)
    (hs : ∀ a b p, (a, p) ∈ A → (b, p) ∈ A → x a = x b → a = b)
    (ht : ∀ a p r, (a, p) ∈ A → (a, r) ∈ A → y p = y r → p = r)
    (hd : ∀ a p, (a, p) ∈ A → x a ≠ y p) :
    Free (enlarged A x y) := by
  let L := line A x y
  -- The last line contains only the new class points.
  have last (u : R ⊕ Option I) (hu : u ≠ inr none) :
      (L u ∩ L (inr none)).card ≤ 1 := by
    apply card_le_one_iff_subset_singleton.mpr
    rcases u with (a | _ | i)
    · refine ⟨inr (some (x a)), ?_⟩
      rintro (p | _ | j) hp <;> simp [L, line, mem_map] at hp ⊢
      exact hp
    · exact (hu rfl).elim
    · refine ⟨inr (some i), ?_⟩
      rintro (p | _ | j) hp <;> simp [L, line, mem_map] at hp ⊢
      exact hp
  -- A common old point of two old lines precludes a common class point.
  have old (a b : R) (hab : a ≠ b) : (L (inl a) ∩ L (inl b)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    rintro (p | i) (r | j) hp hr <;> simp [L, line] at hp hr ⊢
    · exact hf.col_eq hab hp.1 hp.2 hr.1 hr.2
    · exact hab (hs a b p hp.1 hp.2 (Option.some.inj (hr.1.symm.trans hr.2)))
    · exact hab (hs a b r hr.1 hr.2 (Option.some.inj (hp.1.symm.trans hp.2)))
    · exact hp.1.trans hr.1.symm
  -- At most one old point lies in a given complementary class. If it
  -- occurs then the class point is absent.
  have mixed (a : R) (i : I) : (L (inl a) ∩ L (inr (some i))).card ≤ 1 := by
    apply card_le_one_iff.mpr
    rintro (p | _ | j) (r | _ | l) hp hr <;> simp [L, line] at hp hr ⊢
    · exact ht a p r hp.1 hr.1 (hp.2.trans hr.2.symm)
    · exact hd a p hp.1 (hr.1.symm.trans (hr.2.trans hp.2.symm))
    · exact hd a r hr.1 (hp.1.symm.trans (hp.2.trans hr.2.symm))
    · exact hp.1.trans hr.1.symm
  -- Different class lines share only the last point.
  have classes (i j : I) (hij : i ≠ j) :
      (L (inr (some i)) ∩ L (inr (some j))).card ≤ 1 := by
    apply card_le_one_iff_subset_singleton.mpr
    refine ⟨inr none, ?_⟩
    rintro (p | _ | l) hp <;> simp [L, line] at hp ⊢
    all_goals exact hij (hp.1.symm.trans hp.2)
  intro u v huv
  rw [row_enlarged, row_enlarged]
  rcases u with (a | _ | i)
  · rcases v with (b | _ | j)
    · exact old a b fun h => huv (h ▸ rfl)
    · exact last _ huv
    · exact mixed a j
  · rw [inter_comm]
    exact last v huv.symm
  · rcases v with (b | _ | j)
    · rw [inter_comm]
      exact mixed b i
    · exact last _ huv
    · exact classes i j fun h => huv (h ▸ rfl)

/-- Extend the regular square using its matched row and column partitions.
S02 transports the enlarged incidence structure to a plane on `Fin (N q)`. -/
theorem extend_plane {q : ℕ} (hq : 7 ≤ q) {R C I : Type}
    [Fintype R] [Fintype C] [Fintype I] [DecidableEq R] [DecidableEq C] [DecidableEq I]
    (hR : Fintype.card R = q ^ 2 - 1) (hC : Fintype.card C = q ^ 2 - 1)
    (hI : Fintype.card I = k q) {A : Inc R C} (hf : Free A) (hr : Regular q A)
    (x : R → I) (y : C → I)
    (hx : ∀ i, (univ.filter fun a => x a = i).card = q - 1)
    (hy : ∀ i, (univ.filter fun p => y p = i).card = q - 1)
    (hs : ∀ a b p, (a, p) ∈ A → (b, p) ∈ A → x a = x b → a = b)
    (ht : ∀ a p r, (a, p) ∈ A → (a, r) ∈ A → y p = y r → p = r)
    (hd : ∀ a p, (a, p) ∈ A → x a ≠ y p) : HasPlane q := by
  have hq2 : 0 < q ^ 2 := Nat.pow_pos (by omega)
  refine hasPlane_of_regular_free ?_ ?_ ⟨?_, ?_⟩ (free_enlarged hf x y hs ht hd)
  · rw [Fintype.card_sum, Fintype.card_option, hR, hI, k, N]
    omega
  · rw [Fintype.card_sum, Fintype.card_option, hC, hI, k, N]
    omega
  · intro a
    rw [rowDeg, row_enlarged]
    exact card_line A x y hq hI hr.1 hy a
  · intro p
    rw [colDeg, col_enlarged]
    exact card_line (transpose A) y x hq hI (regular_transpose_iff.mpr hr).1 hx p

end Grid.Long
