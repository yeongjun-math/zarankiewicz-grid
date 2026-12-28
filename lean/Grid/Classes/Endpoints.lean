module

public import Grid.Classes.PlaneCut
public import Grid.Classes.EditSplit
public import Grid.Classes.Profiles
public import Grid.Plane.ThreeCells
import Mathlib.Logic.Equiv.Fin.Basic

/-! Construction checks at the boundaries of the parameter domains.
The empty extra slot is S02's three-cell example on the same input plane.
The matching test exhibits both allowed and forbidden singletons.
The modification accepts every list size in the stated interval. -/

public section
namespace Grid.Classes
open Finset Sum Long

variable {q : ℕ} {P₀ : Board (N q)} {L T : Old q}
  {C : Inc (Body q) (Body q)} {x y : Body q → Dir q}

private def spare (q : ℕ) : SplitAxis q ≃ Option (Axis (Body q) (Dir q)) where
  toFun
    | inl a => some (inl a)
    | inr none => some (inr none)
    | inr (some none) => none
    | inr (some (some i)) => some (inr (some i))
  invFun
    | none => inr (some none)
    | some (inl a) => inl a
    | some (inr none) => inr none
    | some (inr (some i)) => inr (some (some i))
  left_inv := by rintro (a | _ | _ | i) <;> rfl
  right_inv := by rintro (_ | a | _ | i) <;> rfl

private def lifted (f : Axis (Body q) (Dir q) ≃ Old q) : SplitAxis q ≃ Fin (N q + 1) :=
  ((spare q).trans (Equiv.optionCongr f)).trans (finSuccEquiv (N q)).symm

private theorem lifted_apply (f : Axis (Body q) (Dir q) ≃ Old q) (z : SplitAxis q) :
    lifted f z = match z with
      | inl a => (f (inl a)).succ
      | inr none => (f (inr none)).succ
      | inr (some none) => 0
      | inr (some (some i)) => (f (inr (some i))).succ := by
  rcases z with (a | _ | _ | i)
  · exact finSuccEquiv_symm_some (f (inl a))
  · exact finSuccEquiv_symm_some (f (inr none))
  · exact finSuccEquiv_symm_none
  · exact finSuccEquiv_symm_some (f (inr (some i)))

/-- If both extra pieces are empty, send the extra pair to the new zero
indices. Every other cell has exactly the original S02 coordinates. -/
theorem IsCut.empty_pair (h : IsCut q P₀ L T C x y) :
    ∃ f g : SplitAxis q ≃ Fin (N q + 1),
      reindex f g (splitFan C x y ∅ ∅) = threeCells P₀ L T := by
  obtain ⟨f,g,rfl,rfl,rfl⟩ := h
  refine ⟨lifted f,lifted g,(reindex_eq_iff _ _ _ _).mpr ?_⟩
  rintro (a | _ | _ | i) (p | _ | _ | j) <;>
    simp [lifted_apply,splitFan,piece,FanCell]

/-- The three-cell construction belongs to type II for the given plane and cut. -/
theorem IsCut.empty_long (h : IsCut q P₀ L T C x y) (hp : Plane q P₀) :
    LongType q (threeCells P₀ L T) := by
  obtain ⟨f,g,he⟩ := h.empty_pair
  have hs : Same x y ∅ ∅ := ⟨⟨0,Nat.succ_pos q⟩,empty_subset _,empty_subset _⟩
  exact (congrArg (LongType q) he).mp (h.construct hp (.inl hs) f g)

/-- The same direction can be split on only one side or on neither side. -/
theorem Frame.empty_sides (h : Frame q C x y) {i : Dir q} {U V : Finset (Body q)}
    (hu : U ⊆ fiber x i) (hv : V ⊆ fiber y i) :
    Free (splitFan C x y U ∅) ∧ Free (splitFan C x y ∅ V) ∧ Free (splitFan C x y ∅ ∅) :=
  ⟨h.split_free (.inl ⟨i,hu,empty_subset _⟩),h.split_free (.inl ⟨i,empty_subset _,hv⟩),
    h.split_free (.inl ⟨i,empty_subset _,empty_subset _⟩)⟩

/-- In every off-diagonal block, a fixed row admits a legal singleton
partner and also has a forbidden partner that creates a rectangle. -/
theorem Frame.singleton_test (h : Frame q C x y) (hq : 7 ≤ q) (a : Body q)
    (j : Dir q) (hne : x a ≠ j) :
    ∃ p r, y p = j ∧ y r = j ∧ (a,p) ∉ C ∧ (a,r) ∈ C ∧
      Cross C x y {a} {p} ∧ Free (splitFan C x y {a} {p}) ∧
      ¬ Free (splitFan C x y {a} {r}) := by
  obtain ⟨r,⟨hr,he⟩,uniq⟩ := h.match_row a j hne
  have hpos : 0 < ((fiber y j).erase r).card := by
    rw [card_erase_of_mem (mem_fiber.mpr he),h.ysize]
    omega
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  obtain ⟨hn,hj⟩ := mem_erase.mp hp
  have h0 : (a,p) ∉ C := fun e => hn (uniq p ⟨e,mem_fiber.mp hj⟩)
  have hx : ({a} : Finset _) ⊆ fiber x (x a) := singleton_subset_iff.mpr (mem_fiber.mpr rfl)
  have hc : Cross C x y {a} {p} :=
    ⟨x a,j,hne,singleton_nonempty _,singleton_nonempty _,hx,
      singleton_subset_iff.mpr hj,by simpa using h0⟩
  refine ⟨p,r,mem_fiber.mp hj,he,h0,hr,hc,h.split_free (.inr hc),?_⟩
  intro hf
  exact (h.split_free_iff hx (singleton_subset_iff.mpr (mem_fiber.mpr he))).mp hf
    a (mem_singleton_self _) r (mem_singleton_self _) hr

/-- Every valid edit gives a boundary board in any numbering. -/
theorem Edit.construct (d : Edit q) (hv : d.Valid) (f g : Option (Old q) ≃ Fin (n q)) :
    ModifiedAt q (reindex f g d.board) d.U.card ∧ ModifiedType q (reindex f g d.board) := by
  have h : ModifiedAt q (reindex f g d.board) d.U.card := ⟨d,hv,rfl,f,g,.inl rfl⟩
  exact ⟨h,h.normalized⟩

/-- The list sizes in the construction have no further restriction.
In particular one may start with a=q−1 and apply Edit.split_zero. -/
theorem Edit.for_size (hp : Plane q P₀) (ho : (L,T) ∉ P₀) {c : Old q} (hc : (L,c) ∈ P₀)
    {a : ℕ} (hl : 1 ≤ a) (hu : a ≤ q - 1) :
    ∃ d : Edit q, d.base = P₀ ∧ d.L = L ∧ d.B = T ∧ d.c = c ∧ d.Valid ∧ d.U.card = a := by
  have size : a ≤ ((row P₀ L).erase c).card := by
    rw [card_erase_of_mem (mem_row.mpr hc),← rowDeg,hp.1.1,k]
    omega
  obtain ⟨U,hs,he⟩ := exists_subset_card_eq size
  have hn : c ∉ U := fun h => (mem_erase.mp (hs h)).1 rfl
  obtain ⟨d,hb,heL,heB,hec,hU⟩ := Edit.of_plane hp ho hc (hs.trans (erase_subset _ _)) hn
  exact ⟨d,hb,heL,heB,hec,by rwa [Edit.Valid,hU,he,and_iff_left hu],by rwa [hU]⟩

variable {A : Board (n q)} {a : ℕ}

/-- In the original coordinates, including transposed realizations, the raw
parameter and the direct-16 split witness determine each other's sizes. -/
theorem ModifiedAt.iff_split (hq : 7 ≤ q) (ha : 2 ≤ a) :
    ModifiedAt q A a ↔ Free A ∧ ∃ s : SplitData q A, s.t + 1 = a ∧ s.h = q - a - 1 := by
  constructor
  · intro h
    obtain ⟨d,f,g,hv,rfl,rfl⟩ := h.coordinates
    refine ⟨(free_reindex_iff _ _ _).mpr d.free,d.splitData hv ha f g,?_,rfl⟩
    change d.U.card - 1 + 1 = d.U.card
    omega
  · rintro ⟨hf,s,rfl,_⟩
    exact Restoration.raw s hq hf

/-- The normalized endpoint corresponds exactly to h=0. The forward
construction uses its complement to keep t strictly positive. -/
theorem ModifiedAt.one_iff_zero (hq : 7 ≤ q) :
    ModifiedAt q A 1 ↔ Free A ∧ ∃ s : SplitData q A, s.h = 0 := by
  constructor
  · intro h
    obtain ⟨hf,s,_,hz⟩ := (iff_split hq (by omega)).mp h.complement
    exact ⟨hf,s,by omega⟩
  · rintro ⟨hf,s,hz⟩
    exact (Restoration.zero s hq hf hz).2

/-- A direct-16 witness exists on the given free board exactly in type III. -/
theorem ModifiedType.iff_split (hq : 7 ≤ q) :
    ModifiedType q A ↔ Free A ∧ Nonempty (SplitData q A) := by
  constructor
  · rintro ⟨a,ha,_,h⟩
    by_cases e : a = 1
    · subst a
      obtain ⟨hf,s,_⟩ := (ModifiedAt.one_iff_zero hq).mp h
      exact ⟨hf,⟨s⟩⟩
    obtain ⟨hf,s,_⟩ := (ModifiedAt.iff_split hq (by omega)).mp h
    exact ⟨hf,⟨s⟩⟩
  · rintro ⟨hf,⟨s⟩⟩
    exact (Restoration.raw s hq hf).normalized

end Grid.Classes
