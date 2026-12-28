module

public import Grid.Paths.Regular
import Mathlib.Tactic.Linarith

/-! Disjoint families in the regular square left after removing the two long objects. -/

@[expose] public section
namespace Grid.Long
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {q : ℕ} {A : Inc X X}
  {S T : Finset X} {a b p r : X}

/-- The axes have equal size but their labels need not correspond. -/
structure Square (q : ℕ) (A : Inc X X) : Prop where
  order : 7 ≤ q
  size : Fintype.card X = q ^ 2 - 1
  free : Free A
  reg : Regular q A

/-- Members of a family may not share a column. -/
def Pack (A : Inc X X) (S : Finset X) : Prop :=
  ∀ ⦃a b p⦄, a ∈ S → b ∈ S → (a,p) ∈ A → (b,p) ∈ A → a = b

/-- The row itself and all the other rows missing it. -/
def apart (A : Inc X X) (a : X) : Finset X :=
  insert a (missedPoints (transpose A) a)

/-- Columns omitted by a family of rows. -/
def holes (A : Inc X X) (S : Finset X) : Finset X :=
  (S.biUnion (row A))ᶜ

@[simp] theorem mem_holes : p ∈ holes A S ↔ ∀ a ∈ S, (a,p) ∉ A := by
  simp [holes]

theorem mem_apart : b ∈ apart A a ↔ a = b ∨ ∀ p, (a,p) ∈ A → (b,p) ∉ A := by
  simp only [apart, mem_insert, mem_missedPoints, NoJoin, mem_transpose]
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

theorem apart_symm (h : b ∈ apart A a) : a ∈ apart A b := by
  rcases mem_apart.mp h with h | h
  · exact mem_apart.mpr (.inl h.symm)
  · exact mem_apart.mpr (.inr fun p hb ha => h p ha hb)

theorem Pack.disjoint_rows (hs : Pack A S) :
    (S : Set X).PairwiseDisjoint (row A) := by
  intro a ha b hb hab
  exact disjoint_left.mpr fun _ hp hp' => hab (hs ha hb (mem_row.mp hp) (mem_row.mp hp'))

theorem Pack.subset_apart (hs : Pack A S) (ha : a ∈ S) : S ⊆ apart A a := by
  intro b hb
  apply mem_apart.mpr
  by_cases h : a = b
  · exact .inl h
  · exact .inr fun _ h₁ h₂ => h (hs ha hb h₁ h₂)

namespace Square
variable (g : Square q A)
include g

theorem dual : Square q (transpose A) :=
  ⟨g.order, g.size, g.free.transpose, regular_transpose_iff.mpr g.reg⟩

theorem card_apart (a : X) : (apart A a).card = q - 1 := by
  have hn : a ∉ missedPoints (transpose A) a := fun h => (mem_missedPoints.mp h).1 rfl
  rw [apart, card_insert_of_notMem hn]
  have h := g.free.transpose.card_missedPoints_add a
  have ha : (row A a).card = q := g.reg.1 a
  simp only [rowDeg_transpose, g.reg.2, col_transpose, sum_const, Nat.nsmul_eq_mul, ha, g.size] at h
  have hq := g.order
  have hsq : q ≤ q ^ 2 := by nlinarith
  rw [Nat.mul_sub, Nat.mul_one, ← sq] at h
  omega

theorem pack_le (hs : Pack A S) : S.card ≤ q - 1 := by
  rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  · exact (card_le_card (hs.subset_apart ha)).trans_eq (g.card_apart a)

theorem eq_apart (hs : Pack A S) (h : S.card = q - 1) (ha : a ∈ S) : S = apart A a :=
  eq_of_subset_of_card_le (hs.subset_apart ha) (by rw [g.card_apart, h])

theorem card_holes (hs : Pack A S) (h : S.card = q - 1) :
    (holes A S).card = q - 1 := by
  have hc (b : X) : (row A b).card = q := g.reg.1 b
  rw [holes, card_compl, g.size, card_biUnion hs.disjoint_rows]
  simp only [hc, sum_const, Nat.nsmul_eq_mul, h, Nat.sub_mul, one_mul, ← sq]
  have hq := g.order
  have : q ≤ q ^ 2 := by nlinarith
  omega

/-- An outsider must meet each member of a full family. -/
theorem meets (hs : Pack A S) (h : S.card = q - 1) (ha : a ∉ S) (hb : b ∈ S) :
    (row A a ∩ row A b).card = 1 := by
  have hab : a ≠ b := fun e => ha (e ▸ hb)
  apply Nat.le_antisymm (g.free a b hab)
  by_contra hn
  apply ha
  rw [g.eq_apart hs h hb]
  apply mem_apart.mpr
  refine .inr fun p hbp hap => hn (card_pos.mpr ?_)
  exact ⟨p, mem_inter.mpr ⟨mem_row.mpr hap, mem_row.mpr hbp⟩⟩

/-- A row outside the family has precisely one point in its omitted set. -/
theorem one_hole (hs : Pack A S) (h : S.card = q - 1) (ha : a ∉ S) :
    (row A a ∩ holes A S).card = 1 := by
  have hd : (S : Set X).PairwiseDisjoint (fun b => row A a ∩ row A b) := by
    intro b hb c hc hbc
    exact Disjoint.mono inter_subset_right inter_subset_right (hs.disjoint_rows hb hc hbc)
  have he := card_sdiff_add_card_inter (row A a) (S.biUnion (row A))
  rw [inter_biUnion, card_biUnion hd, sum_const_nat (fun b hb => g.meets hs h ha hb),
    h, mul_one, show (row A a).card = q from g.reg.1 a] at he
  have heq : row A a ∩ holes A S = row A a \ S.biUnion (row A) := by
    ext p
    simp only [holes, mem_inter, mem_compl, mem_sdiff]
  rw [heq]
  have := g.order
  omega

theorem hit (hs : Pack A S) (h : S.card = q - 1) (ha : a ∉ S) :
    ∃ p ∈ holes A S, (a,p) ∈ A := by
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (row A a ∩ holes A S).card by
    rw [g.one_hole hs h ha]; decide)
  exact ⟨p, (mem_inter.mp hp).2, mem_row.mp (mem_inter.mp hp).1⟩

theorem pack_holes (hs : Pack A S) (h : S.card = q - 1) : Pack (transpose A) (holes A S) := by
  intro p r a hp hr hpa hra
  have hap := mem_transpose.mp hpa
  have ha : a ∉ S := fun ha => mem_holes.mp hp a ha hap
  exact card_le_one_iff.mp (g.one_hole hs h ha).le
    (mem_inter.mpr ⟨mem_row.mpr hap, hp⟩)
    (mem_inter.mpr ⟨mem_row.mpr (mem_transpose.mp hra), hr⟩)

/-- An overlap would identify both omitted sets with the same family of unjoined columns. -/
theorem holes_disjoint (hs : Pack A S) (h : S.card = q - 1)
    (ht : Pack A T) (h' : T.card = q - 1) (hd : Disjoint S T) :
    Disjoint (holes A S) (holes A T) := by
  apply disjoint_left.mpr
  intro p hp hp'
  have he := (g.dual.eq_apart (g.pack_holes hs h) (g.card_holes hs h) hp).trans
    (g.dual.eq_apart (g.pack_holes ht h') (g.card_holes ht h') hp').symm
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by have := g.order; omega)
  obtain ⟨r, hr, har⟩ := g.hit ht h' (disjoint_left.mp hd ha)
  exact mem_holes.mp (he.symm ▸ hr : r ∈ holes A S) a ha har

/-- A second disjoint family covers precisely one omitted point per member. -/
theorem common_holes (hs : Pack A S) (h : S.card = q - 1)
    (ht : Pack A T) (hd : Disjoint S T) :
    (holes A S ∩ holes A T).card = q - 1 - T.card := by
  have hp : (T : Set X).PairwiseDisjoint (fun b => row A b ∩ holes A S) := by
    intro b hb c hc hbc
    exact Disjoint.mono inter_subset_left inter_subset_left (ht.disjoint_rows hb hc hbc)
  have he := card_sdiff_add_card_inter (holes A S) (T.biUnion (row A))
  rw [inter_comm, biUnion_inter, card_biUnion hp,
    sum_const_nat (fun b hb => g.one_hole hs h (disjoint_right.mp hd hb)),
    mul_one, g.card_holes hs h] at he
  have heq : holes A S ∩ holes A T = holes A S \ T.biUnion (row A) := by
    ext p
    simp only [holes, mem_inter, mem_compl, mem_sdiff]
  rw [heq]
  omega

/-- If a misses p, the number of rows through p avoiding a equals the
number of points on a not joined to p, by the two path counts. For p
omitted by a full family and a outside it this number is at most one. -/
theorem unique_avoider (hs : Pack A S) (h : S.card = q - 1)
    (ha : a ∉ S) (hp : p ∈ holes A S) (hap : (a,p) ∉ A) :
    (col A p ∩ apart A a).card ≤ 1 := by
  have hm : missedPoints A p ⊆ holes A S := by
    rw [g.dual.eq_apart (g.pack_holes hs h) (g.card_holes hs h) hp, apart, transpose_transpose]
    exact subset_insert _ _
  have hu := (card_le_card (inter_subset_inter (Subset.refl (row A a)) hm)).trans_eq
    (g.one_hole hs h ha)
  have h₁ := g.free.kappa_add_card_missed hap
  have h₂ := g.free.transpose.kappa_add_card_missed (mt mem_transpose.mp hap)
  rw [g.reg.1] at h₁
  rw [kappa_transpose, row_transpose, rowDeg_transpose, g.reg.2] at h₂
  have he : col A p ∩ apart A a = col A p ∩ missedPoints (transpose A) a := by
    ext b
    by_cases hb : b = a
    · simp [hb, hap]
    · simp [apart, hb]
  rw [he]
  omega

end Square
end Grid.Long
