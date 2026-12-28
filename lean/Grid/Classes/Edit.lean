module

public import Grid.Classes.Transport
public import Grid.Plane.Regular
public import Mathlib.Data.Fintype.Option

/-! The one-line, one-point modification of Appendix B. In the plane, H is BC
and M is the pencil BA_j for the chosen list U. The fields describing this pencil
are redundant coordinates. The theorem of_plane constructs them from just L,B,c,U. -/

@[expose] public section
namespace Grid.Classes
open Finset

abbrev Old (q : ℕ) := Fin (N q)

/-- C is named c. U is the set of listed points, excluding c.
No conclusion about the new board is a field. -/
structure Edit (q : ℕ) where
  base : Board (N q)
  plane : Plane q base
  L : Old q
  B : Old q
  c : Old q
  H : Old q
  U : Finset (Old q)
  M : Finset (Old q)
  off : (L,B) ∉ base
  onL : (L,c) ∈ base
  onB : (H,B) ∈ base
  corner : (H,c) ∈ base
  subU : U ⊆ row base L
  subM : M ⊆ col base B
  omitC : c ∉ U
  omitH : H ∉ M
  trace : ∀ l x, (l,B) ∈ base → (L,x) ∈ base → (l,x) ∈ base → (l ∈ M ↔ x ∈ U)

namespace Edit

variable {q : ℕ} (d : Edit q)

theorem BC : d.B ≠ d.c := fun e => d.off (e.symm ▸ d.onL)
theorem LH : d.L ≠ d.H := fun e => d.off (e.symm ▸ d.onB)
theorem Bout : d.B ∉ d.U := fun h => d.off (mem_row.mp (d.subU h))
theorem Lout : d.L ∉ d.M := fun h => d.off (mem_col.mp (d.subM h))

/-- Any permitted list in any plane admits exactly the indicated pencil construction.
Size restrictions are imposed separately when using the construction for type III. -/
theorem of_plane {P₀ : Board (N q)} (hp : Plane q P₀) {L B c : Old q}
    (ho : (L,B) ∉ P₀) (hl : (L,c) ∈ P₀) {U : Finset (Old q)}
    (hu : U ⊆ row P₀ L) (hc : c ∉ U) :
    ∃ d : Edit q, d.base = P₀ ∧ d.L = L ∧ d.B = B ∧ d.c = c ∧ d.U = U := by
  have hbc : B ≠ c := fun e => ho (e.symm ▸ hl)
  obtain ⟨H,hh⟩ := card_pos.mp (show 0 < (col P₀ B ∩ col P₀ c).card by
    rw [hp.2.2 _ _ hbc]; decide)
  rw [mem_inter, mem_col, mem_col] at hh
  let M := (col P₀ B).filter fun l => ∃ x ∈ U, (l,x) ∈ P₀
  have eq (l x) (hb : (l,B) ∈ P₀) (hx : (L,x) ∈ P₀) (he : (l,x) ∈ P₀) :
      l ∈ M ↔ x ∈ U := by
    constructor
    · intro hm
      obtain ⟨y,hy,hey⟩ := (mem_filter.mp hm).2
      have hne : l ≠ L := fun h => ho (h ▸ hb)
      exact (hp.free.col_eq hne hey (mem_row.mp (hu hy)) he hx) ▸ hy
    · exact fun h => mem_filter.mpr ⟨mem_col.mpr hb,x,h,he⟩
  exact ⟨⟨P₀,hp,L,B,c,H,U,M,ho,hl,hh.1,hh.2,hu,filter_subset _ _,hc,
    mt (eq H c hh.1 hl hh.2).mp hc,eq⟩,rfl,rfl,rfl,rfl,rfl⟩

/-- The input plane and the incidence rule are symmetric in lines and points. -/
def dual : Edit q where
  base := transpose d.base
  plane := ⟨regular_transpose_iff.mpr d.plane.1,by simpa only [row_transpose] using d.plane.2.2,
    by simpa only [col_transpose] using d.plane.2.1⟩
  L := d.B
  B := d.L
  c := d.H
  H := d.c
  U := d.M
  M := d.U
  off := mt mem_transpose.mp d.off
  onL := mem_transpose.mpr d.onB
  onB := mem_transpose.mpr d.onL
  corner := mem_transpose.mpr d.corner
  subU := by rw [row_transpose]; exact d.subM
  subM := by rw [col_transpose]; exact d.subU
  omitC := d.omitH
  omitH := d.omitC
  trace := fun x l hx hl he =>
    (d.trace l x (mem_transpose.mp hl) (mem_transpose.mp hx) (mem_transpose.mp he)).symm

theorem pencil (l : Old q) :
    l ∈ d.M ↔ (l,d.B) ∈ d.base ∧ ∃ x ∈ d.U, (l,x) ∈ d.base := by
  constructor
  · intro hl
    have hb := mem_col.mp (d.subM hl)
    have hne : l ≠ d.L := fun e => d.Lout (e ▸ hl)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (row d.base l ∩ row d.base d.L).card by
      rw [d.plane.2.1 _ _ hne]; decide)
    rw [mem_inter, mem_row, mem_row] at hx
    exact ⟨hb,x,(d.trace _ _ hb hx.2 hx.1).mp hl,hx.1⟩
  · rintro ⟨hb,x,hx,he⟩
    exact (d.trace _ _ hb (mem_row.mp (d.subU hx)) he).mpr hx

theorem card_pencil : d.M.card = d.U.card := by
  have lift (l) (hl : l ∈ d.M) : ∃ x, x ∈ d.U ∧ (l,x) ∈ d.base :=
    ((d.pencil l).mp hl).2
  choose! f hf using lift
  apply card_bij (fun l _ => f l)
  · exact fun l hl => (hf l hl).1
  · intro l hl m hm e
    have ne : d.B ≠ f m := fun h => d.Bout (h.symm ▸ (hf m hm).1)
    exact d.plane.free.row_eq ne (mem_col.mp (d.subM hl)) (e ▸ (hf l hl).2)
      (mem_col.mp (d.subM hm)) (hf m hm).2
  · intro x hx
    obtain ⟨_,l,hl,hlx⟩ := (d.dual.pencil x).mp hx
    have ne : l ≠ d.L := fun e => d.Lout (e ▸ hl)
    exact ⟨l,hl,d.plane.free.col_eq ne (hf l hl).2 (mem_row.mp (d.subU (hf l hl).1))
      (mem_transpose.mp hlx) (mem_row.mp (d.subU hx))⟩

/-- The sharp range before normalization. -/
def Valid : Prop := 1 ≤ d.U.card ∧ d.U.card ≤ q - 1

/-- Old cells lose precisely L×U, M×B, and (H,c). The new line is I,
the new point is p. They have no common mark. -/
def Cell : Option (Old q) → Option (Old q) → Prop
  | none, none => False
  | none, some x => x = d.B ∨ x = d.c ∨ x ∈ d.U
  | some l, none => l = d.L ∨ l = d.H ∨ l ∈ d.M
  | some l, some x => (l,x) ∈ d.base ∧ ¬ (l = d.L ∧ x ∈ d.U) ∧
      ¬ (l ∈ d.M ∧ x = d.B) ∧ ¬ (l = d.H ∧ x = d.c)

noncomputable def board : Inc (Option (Old q)) (Option (Old q)) := by
  classical
  exact univ.filter fun z => d.Cell z.1 z.2

@[simp] theorem mem_board {l x} : (l,x) ∈ d.board ↔ d.Cell l x := by
  simp [board]

theorem transpose_board : transpose d.board = d.dual.board := by
  apply Finset.ext
  rintro ⟨(_ | l),(_ | x)⟩ <;> simp only [mem_transpose, mem_board, Cell, dual]
  tauto

/-- Old lines through the new point cannot share a retained old point. -/
private theorem separate {l m x : Old q} (hl : d.Cell (some l) none)
    (hm : d.Cell (some m) none) (hx : d.Cell (some l) (some x))
    (hy : d.Cell (some m) (some x)) : l = m := by
  simp only [Cell] at hl hm hx hy
  have first (r) (hr : r ≠ d.L) (hrB : (r,d.B) ∈ d.base)
      (hrx : (r,x) ∈ d.base) (hdel : ¬ (r = d.H ∧ x = d.c))
      (hLx : (d.L,x) ∈ d.base) (hU : x ∉ d.U) (h : r = d.H ∨ r ∈ d.M) : False := by
    rcases h with rfl | h
    · exact hdel ⟨rfl,d.plane.free.col_eq hr hrx hLx d.corner d.onL⟩
    · exact hU ((d.trace r x hrB hLx hrx).mp h)
  have through (r) (h : r = d.H ∨ r ∈ d.M) : (r,d.B) ∈ d.base :=
    h.elim (fun e => e.symm ▸ d.onB) (fun e => mem_col.mp (d.subM e))
  by_contra hn
  rcases hl with rfl | hl
  · exact first m (Ne.symm hn) (through m (hm.resolve_left (Ne.symm hn))) hy.1 hy.2.2.2 hx.1
      (fun h => hx.2.1 ⟨rfl,h⟩) (hm.resolve_left (Ne.symm hn))
  rcases hm with rfl | hm
  · exact first l hn (through l hl) hx.1 hx.2.2.2 hy.1 (fun h => hy.2.1 ⟨rfl,h⟩) hl
  have e := d.plane.free.col_eq hn hx.1 hy.1 (through l hl) (through m hm)
  exact hn ((hl.resolve_right (fun h => hx.2.2.1 ⟨h,e⟩)).trans
    (hm.resolve_right (fun h => hy.2.2.1 ⟨h,e⟩)).symm)

private theorem new_col {l m : Option (Old q)} {x : Old q}
    (hl : (l,none) ∈ d.board) (hm : (m,none) ∈ d.board)
    (hx : (l,some x) ∈ d.board) (hy : (m,some x) ∈ d.board) : l = m := by
  cases l <;> cases m <;> simp only [mem_board,Cell] at hl hm hx hy
  exact congrArg some (d.separate hl hm hx hy)

theorem free : Free d.board := by
  have col := @d.new_col
  have row := @d.dual.new_col
  rw [← d.transpose_board] at row
  simp only [mem_transpose] at row
  apply free_iff_no_rectangle.mpr
  rintro (_ | l) (_ | m) (_ | x) (_ | y) hn he ha hb hc hd
  all_goals try contradiction
  all_goals try exact hn (col ha hc hb hd)
  all_goals try exact hn (col hb hd ha hc)
  all_goals try exact he (row ha hb hc hd)
  all_goals try exact he (row hc hd ha hb)
  exact free_iff_no_rectangle.mp d.plane.free (mt (congrArg some) hn) (mt (congrArg some) he)
    ((d.mem_board.mp ha).1) ((d.mem_board.mp hb).1) ((d.mem_board.mp hc).1) ((d.mem_board.mp hd).1)

end Edit
end Grid.Classes
