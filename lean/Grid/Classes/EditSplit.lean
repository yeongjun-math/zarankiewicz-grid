module

public import Grid.Classes.Normalize

/-! Check the full converse of the direct-16 witness map. Given a plane
modification with a≥2, construct SplitData with t=a−1, h=q−a−1, including
the endpoint h=0. No appeal to an existence theorem for exceptional shapes. -/

@[expose] public section
namespace Grid.Classes.Edit
open Finset

variable {q : ℕ} (d : Edit q)

/-- The points that remain on BC in addition to the split point pair. -/
def rest : Finset (Old q) := row d.base d.H \ {d.c,d.B}

private theorem rest_card : d.rest.card = k q - 2 := by
  have hs : ({d.c,d.B} : Finset _) ⊆ row d.base d.H :=
    insert_subset_iff.mpr ⟨mem_row.mpr d.corner,singleton_subset_iff.mpr (mem_row.mpr d.onB)⟩
  rw [rest,card_sdiff_of_subset hs,card_pair d.BC.symm,← rowDeg,d.plane.1.1]

private theorem rest_off {z : Old q} (hz : z ∈ d.rest) : (d.L,z) ∉ d.base := by
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hz
  exact fun he => hn (mem_insert.mpr (.inl
    (d.plane.free.col_eq d.LH he (mem_row.mp hh) d.onL d.corner)))

private theorem parts :
    Disjoint d.opposite.U d.U ∧ Disjoint d.opposite.U d.rest ∧ Disjoint d.U d.rest := by
  refine ⟨disjoint_left.mpr (fun x ha hc => (mem_sdiff.mp ha).2 (mem_insert_of_mem hc)),
    disjoint_left.mpr (fun _ ha hz => d.rest_off hz (mem_row.mp (d.opposite.subU ha))),
    disjoint_left.mpr (fun _ hc hz => d.rest_off hz (mem_row.mp (d.subU hc)))⟩

private theorem line_row :
    row d.board (some d.L) = {some d.c,none} ∪ d.opposite.U.map Function.Embedding.some := by
  ext x
  cases x with
  | none => simp [Cell]
  | some z =>
    by_cases e : z = d.c
    · simp [e,Cell,d.onL,d.omitC,d.LH,d.Lout]
    simp [Cell,d.Lout,e,opposite,mem_map]

private theorem added_row :
    row d.board none = {some d.c,some d.B} ∪ d.U.map Function.Embedding.some := by
  ext x
  cases x <;> simp [Cell,mem_map,or_left_comm]

private theorem join_row :
    row d.board (some d.H) = {none,some d.B} ∪ d.rest.map Function.Embedding.some := by
  ext x
  cases x with
  | none => simp [Cell]
  | some z =>
    by_cases e : z = d.B
    · simp [e,Cell,d.onB,d.BC,d.LH.symm,d.omitH]
    simp [Cell,d.omitH,d.LH.symm,e,rest,mem_map]

private theorem apart_lists {x y : Old q} (hx : x ∈ d.opposite.U) (hy : y ∈ d.U) :
    NoJoin d.board (some x) (some y) := by
  have hne : x ≠ y := fun e => disjoint_left.mp d.parts.1 hx (e.symm ▸ hy)
  refine ⟨mt Option.some.inj hne,?_⟩
  rintro (_ | l) h₁ h₂
  · rw [← mem_row,d.added_row] at h₁
    have hxc : x ≠ d.c := fun e => d.opposite.omitC (e ▸ hx)
    have hxb : x ≠ d.B := fun e => d.opposite.Bout (e ▸ hx)
    simp [hxc,hxb,mem_map,disjoint_left.mp d.parts.1 hx] at h₁
  · have a := d.mem_board.mp h₁
    have b := d.mem_board.mp h₂
    have hl := d.plane.free.row_eq hne a.1 b.1
      (mem_row.mp (d.opposite.subU hx)) (mem_row.mp (d.subU hy))
    exact b.2.1 ⟨hl,hy⟩

private theorem apart_join {z : Old q} (hz : z ∈ d.rest) :
    NoJoin d.board (some d.c) (some z) := by
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hn
  refine ⟨mt Option.some.inj (Ne.symm hn.1),?_⟩
  rintro (_ | l) h₁ h₂
  · rw [← mem_row,d.added_row] at h₂
    simp [hn.1,hn.2,mem_map,disjoint_right.mp d.parts.2.2 hz] at h₂
  · have a := d.mem_board.mp h₁
    have b := d.mem_board.mp h₂
    have hl := d.plane.free.row_eq (Ne.symm hn.1) a.1 b.1 d.corner (mem_row.mp hh)
    exact a.2.2.2 ⟨hl,rfl⟩

/-- Each moved line retains its original intersection with L. -/
private theorem keep {l x : Old q} (hl : l ∈ d.M) (hx : x ∈ d.U)
    (he : (l,x) ∈ d.base) : (some l,some x) ∈ d.board := by
  have ne : l ≠ d.L := fun e => d.Lout (e ▸ hl)
  have nh : l ≠ d.H := fun e => d.omitH (e ▸ hl)
  have nb : x ≠ d.B := fun e => d.Bout (e ▸ hx)
  simp [Cell,ne,nh,nb,he]

private theorem through_new :
    Connects d.board none (some d.L) (some d.H) (d.U.map Function.Embedding.some) := by
  constructor
  · rintro (_ | l) he hn hh
    · exact (d.mem_board.mp he).elim
    have h₁ : l ≠ d.L := fun e => hn (congrArg some e)
    have h₂ : l ≠ d.H := fun e => hh (congrArg some e)
    have hl : l ∈ d.M := by simpa [Cell,h₁,h₂] using he
    obtain ⟨_,x,hx,h⟩ := (d.pencil l).mp hl
    exact ⟨some x,mem_map.mpr ⟨x,hx,rfl⟩,d.keep hl hx h⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨_,l,hl,h⟩ := (d.dual.pencil x).mp hx
    have ne : l ≠ d.L := fun e => d.Lout (e ▸ hl)
    have nh : l ≠ d.H := fun e => d.omitH (e ▸ hl)
    exact ⟨some l,mt Option.some.inj ne,mt Option.some.inj nh,
      d.mem_board.mpr (.inr (.inr hl)),d.keep hl hx (mem_transpose.mp h)⟩

private theorem map_connects {D : Inc (Option (Old q)) (Option (Old q))}
    {z l m : Option (Old q)} {U : Finset (Option (Old q))}
    (h : Connects D z l m U) {X : Type} [DecidableEq X]
    (f g : Option (Old q) ≃ X) :
    Connects (reindex f g D) (g z) (f l) (f m) (U.map g.toEmbedding) := by
  constructor
  · intro r
    obtain ⟨i,rfl⟩ := f.surjective r
    rw [mem_reindex,f.injective.ne_iff,f.injective.ne_iff]
    intro hi hn hm
    obtain ⟨x,hx,hix⟩ := h.1 i hi hn hm
    exact ⟨g x,mem_map.mpr ⟨x,hx,rfl⟩,(mem_reindex _ _ _ _ _).mpr hix⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    obtain ⟨i,h₁,h₂,hi,hix⟩ := h.2 x hx
    exact ⟨f i,f.injective.ne h₁,f.injective.ne h₂,
      (mem_reindex _ _ _ _ _).mpr hi,(mem_reindex _ _ _ _ _).mpr hix⟩

/-- Transport both directions of Connects to the complementary pencil through B. -/
private theorem through_old :
    Connects d.board (some d.B) none (some d.H) (d.opposite.U.map Function.Embedding.some) := by
  let f := Equiv.swap none (some d.L)
  let g := Equiv.swap none (some d.B)
  have hi : f (some d.H) = some d.H :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [d.LH.symm])
  have hg : (d.opposite.U.map Function.Embedding.some).map g.toEmbedding =
      d.opposite.U.map Function.Embedding.some := by
    rw [map_map]
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      have hn : x ≠ d.B := fun e => d.opposite.Bout (e ▸ hx)
      have e : g (some x) = some x := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hn])
      exact mem_map.mpr ⟨x,hx,e.symm⟩
    · simp
  have h := map_connects d.opposite.through_new f g
  rw [hg, show d.opposite.H = d.H from rfl, hi, show d.opposite.L = d.L from rfl,
    show f (some d.L) = none from Equiv.swap_apply_right _ _,
    show g none = some d.B from Equiv.swap_apply_left _ _] at h
  rw [← d.swap_board]
  exact h

private theorem map_apart {z w : Option (Old q)} (h : NoJoin d.board z w)
    (f g : Option (Old q) ≃ Fin (n q)) : NoJoin (reindex f g d.board) (g z) (g w) := by
  refine ⟨g.injective.ne h.1,?_⟩
  intro r
  obtain ⟨i,rfl⟩ := f.surjective r
  rw [mem_reindex,mem_reindex]
  exact h.2 _

/-- The three lines, three points, deficits, noncollinearities and pencils of
direct 16 are obtained with the chosen labels. Only t must be positive. -/
def splitData (hv : d.Valid) (ha : 2 ≤ d.U.card) (f g : Option (Old q) ≃ Fin (n q)) :
    SplitData q (reindex f g d.board) where
  t := d.U.card - 1
  h := q - d.U.card - 1
  t_pos := by omega
  total := by have := hv.2; unfold k; omega
  i := f (some d.L)
  N := f none
  T := f (some d.H)
  r := g (some d.c)
  p := g none
  q' := g (some d.B)
  A' := (d.opposite.U.map Function.Embedding.some).map g.toEmbedding
  C' := (d.U.map Function.Embedding.some).map g.toEmbedding
  Z' := (d.rest.map Function.Embedding.some).map g.toEmbedding
  lines := by simp [d.LH]
  points := by simp [d.BC.symm]
  separate := by
    have h₁ : d.c ∉ d.opposite.U := d.opposite.omitC
    have h₂ : d.B ∉ d.opposite.U := d.opposite.Bout
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_union,mem_map_equiv,
      Equiv.symm_apply_apply]
    simp [mem_map,h₁,h₂,d.omitC,d.Bout,rest]
  parts := by
    simp only [disjoint_map]
    exact d.parts
  row_i := by
    rw [row_reindex,d.line_row,map_union,map_insert,map_singleton]
    rfl
  row_N := by
    rw [row_reindex,d.added_row,map_union,map_insert,map_singleton]
    rfl
  row_T := by
    rw [row_reindex,d.join_row,map_union,map_insert,map_singleton]
    rfl
  size_A := by
    rw [card_map,card_map,opposite_card]
    have := hv.2
    omega
  size_C := by rw [card_map,card_map]; omega
  size_Z := by rw [card_map,card_map,d.rest_card]
  u_i := by
    rw [u,rowDeg_reindex]
    have := (d.degrees hv).1
    omega
  u_N := by
    rw [u,rowDeg_reindex]
    have := (d.degrees hv).2.2.1
    omega
  u_other := by
    intro r
    obtain ⟨_ | l,rfl⟩ := f.surjective r
    · simp
    · intro hn _
      rw [u_eq_zero_iff,rowDeg_reindex,d.other_row l (fun e => hn (congrArg f (congrArg some e)))]
  v_p := by
    rw [v,colDeg_reindex]
    have := (d.degrees hv).2.2.2.1
    omega
  v_q' := by
    rw [v,colDeg_reindex]
    have := (d.degrees hv).2.1
    omega
  v_other := by
    intro z
    obtain ⟨_ | x,rfl⟩ := g.surjective z
    · simp
    · intro _ hn
      rw [v_eq_zero_iff,colDeg_reindex,d.other_col x (fun e => hn (congrArg g (congrArg some e)))]
  apart_AC := by
    intro z hz w hw
    obtain ⟨a,ha',rfl⟩ := mem_map.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha'
    obtain ⟨b,hb',rfl⟩ := mem_map.mp hw
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb'
    exact d.map_apart (d.apart_lists hx hy) f g
  apart_rZ := by
    intro z hz
    obtain ⟨a,ha',rfl⟩ := mem_map.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha'
    exact d.map_apart (d.apart_join hx) f g
  through_p := by exact map_connects d.through_new f g
  through_q' := by exact map_connects d.through_old f g

/-- At the endpoint the constructed witness has h=0 and still reconstructs
with a=q−1 before normalization. -/
theorem split_zero (hq : 7 ≤ q) (he : d.U.card = q - 1)
    (f g : Option (Old q) ≃ Fin (n q)) :
    ∃ s : SplitData q (reindex f g d.board), s.t = q - 2 ∧ s.h = 0 ∧
      ModifiedAt q (reindex f g d.board) (q - 1) ∧ ModifiedAt q (reindex f g d.board) 1 := by
  have hv : d.Valid := by rw [Valid,he]; omega
  let s := d.splitData hv (by omega) f g
  have ht : s.t = q - 2 := by change d.U.card - 1 = q - 2; omega
  have hz : s.h = 0 := by change q - d.U.card - 1 = 0; omega
  exact ⟨s,ht,hz,Restoration.zero s hq ((free_reindex_iff _ _ _).mpr d.free) hz⟩

end Grid.Classes.Edit
