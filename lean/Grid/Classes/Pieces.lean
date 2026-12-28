module

public import Grid.Classes.Frame

/-! The two allowed plans of Appendix B. Use the extra (none) label for
the pair (U,V). Each of the other labels keeps the complement in its family. -/

@[expose] public section
namespace Grid.Classes
open Finset Sum Long

variable {X I : Type} [DecidableEq X]

def piece (x : X → I) (U : Finset X) (a : X) : Option I :=
  if a ∈ U then none else some (x a)

@[simp] theorem piece_none (x : X → I) (U : Finset X) (a : X) :
    piece x U a = none ↔ a ∈ U := by simp [piece]

@[simp] theorem piece_some (x : X → I) (U : Finset X) (a : X) (i : I) :
    piece x U a = some i ↔ x a = i ∧ a ∉ U := by
  by_cases h : a ∈ U <;> simp [piece,h]

@[simp] theorem extra_fiber [Fintype X] [DecidableEq I] (x : X → I) (U : Finset X) :
    fiber (piece x U) none = U := by ext; simp

@[simp] theorem retained_fiber [Fintype X] [DecidableEq I] (x : X → I) (U : Finset X) (i : I) :
    fiber (piece x U) (some i) = fiber x i \ U := by ext; simp

private theorem piece_refines [Fintype X] [DecidableEq I] {x : X → I} {U : Finset X}
    {i : I} (h : U ⊆ fiber x i) {a b : X} (he : piece x U a = piece x U b) : x a = x b := by
  by_cases ha : a ∈ U
  · have hb := (piece_none x U b).mp (he.symm.trans ((piece_none x U a).mpr ha))
    exact (mem_fiber.mp (h ha)).trans (mem_fiber.mp (h hb)).symm
  · have e : piece x U b = some (x a) := he.symm.trans ((piece_some x U a _).mpr ⟨rfl,ha⟩)
    exact ((piece_some _ _ _ _).mp e).1.symm

variable {q : ℕ} {C : Inc (Body q) (Body q)} {x y : Body q → Dir q}
  {U V : Finset (Body q)} {i j : Dir q}

/-- One direction on the two sides, independently split. Either part on either side
may be empty. -/
def Same (x y : Body q → Dir q) (U V : Finset (Body q)) : Prop :=
  ∃ i, U ⊆ fiber x i ∧ V ⊆ fiber y i

/-- Different directions. The extra pair is nonempty on both sides and avoids
the matching of its block. -/
def Cross (C : Inc (Body q) (Body q)) (x y : Body q → Dir q)
    (U V : Finset (Body q)) : Prop :=
  ∃ i j, i ≠ j ∧ U.Nonempty ∧ V.Nonempty ∧ U ⊆ fiber x i ∧ V ⊆ fiber y j ∧
    ∀ a ∈ U, ∀ p ∈ V, (a,p) ∉ C

abbrev SplitAxis (q : ℕ) := Axis (Body q) (Slot q)

noncomputable def splitFan (C : Inc (Body q) (Body q)) (x y : Body q → Dir q)
    (U V : Finset (Body q)) : Inc (SplitAxis q) (SplitAxis q) :=
  fan C (piece x U) (piece y V)

/-- Type II. The frame is the cut plane (see Frame.to_plane and LongType.iff_plane). -/
def LongType (q : ℕ) (A : Board (n q)) : Prop :=
  ∃ C x y U V, Frame q C x y ∧ (Same x y U V ∨ Cross C x y U V) ∧
    Realizes (splitFan C x y U V) A

theorem Same.not_cross (hs : Same x y U V) (hc : Cross C x y U V) : False := by
  obtain ⟨k,hu,hv⟩ := hs
  obtain ⟨i,j,hij,⟨a,ha⟩,⟨p,hp⟩,hi,hj,_⟩ := hc
  exact hij (by rw [← mem_fiber.mp (hi ha), mem_fiber.mp (hu ha),
    ← mem_fiber.mp (hv hp), mem_fiber.mp (hj hp)])

/-- For different directions the perfect matching forces both retained pieces
to be nonempty too. This is a consequence, not an additional input. -/
theorem Frame.cross_proper (h : Frame q C x y) (hne : i ≠ j)
    (hu : U.Nonempty) (hv : V.Nonempty) (hi : U ⊆ fiber x i) (hj : V ⊆ fiber y j)
    (hg : ∀ a ∈ U, ∀ p ∈ V, (a,p) ∉ C) :
    (fiber x i \ U).Nonempty ∧ (fiber y j \ V).Nonempty := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨p,hp⟩ := hv
  obtain ⟨hr,hc⟩ := (h.blocks i j).2 hne
  obtain ⟨b,⟨hb,hbp⟩,_⟩ := hc p (hj hp)
  obtain ⟨r,⟨hr,har⟩,_⟩ := hr a (hi ha)
  exact ⟨⟨b,mem_sdiff.mpr ⟨hb,fun e => hg b e p hp hbp⟩⟩,
    ⟨r,mem_sdiff.mpr ⟨hr,fun e => hg a ha r e har⟩⟩⟩

/-- Avoiding the matching is necessary as well as sufficient. -/
theorem Frame.split_free_iff (h : Frame q C x y) (hi : U ⊆ fiber x i) (hj : V ⊆ fiber y j) :
    Free (splitFan C x y U V) ↔ ∀ a ∈ U, ∀ p ∈ V, (a,p) ∉ C := by
  constructor
  · intro hf a ha p hp hap
    exact (fits_of_free_fan hf).gap a p hap (by simp [ha,hp,piece])
  · intro hg
    apply (free_fan_iff.mpr ⟨h.free,?_⟩)
    constructor
    · exact fun a b p ha hb e => h.fits.rows a b p ha hb (piece_refines hi e)
    · exact fun a p r hp hr e => h.fits.cols a p r hp hr (piece_refines hj e)
    · intro a p hap he
      by_cases ha : a ∈ U
      · exact hg a ha p ((piece_none _ _ _).mp (he.symm.trans ((piece_none _ _ _).mpr ha))) hap
      · have h' := (piece_some y V p (x a)).mp
          (he.symm.trans ((piece_some _ _ a _).mpr ⟨rfl,ha⟩))
        exact h.fits.gap a p hap h'.1.symm

theorem Frame.split_free (h : Frame q C x y) (hp : Same x y U V ∨ Cross C x y U V) :
    Free (splitFan C x y U V) := by
  rcases hp with ⟨i,hi,hj⟩ | ⟨i,j,_,_,_,hi,hj,hg⟩
  · exact (h.split_free_iff hi hj).mpr fun a ha p hp =>
      (h.blocks i i).1 rfl a (hi ha) p (hj hp)
  · exact (h.split_free_iff hi hj).mpr hg

theorem split_size (hq : 7 ≤ q) : Fintype.card (SplitAxis q) = n q := by
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
    Fintype.card_fin, n, N, k]
  have : 0 < q ^ 2 := Nat.pow_pos (by omega)
  omega

theorem Frame.split_marks (h : Frame q C x y) (hq : 7 ≤ q) (U V : Finset (Body q)) :
    e (splitFan C x y U V) = P q + 3 := by
  rw [splitFan, fan_marks, h.regular.e_eq, Fintype.card_option,
    Fintype.card_fin, Fintype.card_fin, P, N, k, Nat.mul_sub, Nat.mul_one,
    Nat.add_mul q 1, Nat.one_mul, Nat.mul_add q, Nat.mul_add q, Nat.mul_one, ← Nat.pow_two]
  have : q ≤ q * q ^ 2 := Nat.le_mul_of_pos_right q (Nat.pow_pos (by omega))
  have : 0 < q ^ 2 := Nat.pow_pos (by omega)
  omega

/-- Degree formulas in construction coordinates, including zero-size pieces. -/
theorem Frame.split_degrees (h : Frame q C x y) (U V : Finset (Body q)) :
    let D := splitFan C x y U V
    rowDeg D (inr none) = q + 2 ∧ colDeg D (inr none) = q + 2 ∧
    (∀ a, rowDeg D (inl a) = k q) ∧ (∀ p, colDeg D (inl p) = k q) ∧
    (∀ i, rowDeg D (inr (some i)) = (fiber (piece y V) i).card + 2) ∧
    (∀ i, colDeg D (inr (some i)) = (fiber (piece x U) i).card + 2) := by
  simp [splitFan, fan_row_last, fan_col_last, Fintype.card_option, Fintype.card_fin,
    fan_row_old, fan_col_old, h.regular.1, h.regular.2, fan_row_pair, fan_col_pair, k]


/-- The long objects are unique on their respective axes and do not meet. -/
def LongPair {R T : Type} [Fintype R] [Fintype T] [DecidableEq R] [DecidableEq T]
    (q : ℕ) (D : Inc R T) : Prop :=
  ∃ l t, (l,t) ∉ D ∧ rowDeg D l = q + 2 ∧ colDeg D t = q + 2 ∧
    (∀ i, i ≠ l → rowDeg D i ≤ k q) ∧ (∀ p, p ≠ t → colDeg D p ≤ k q)

theorem LongPair.realize {R T : Type} [Fintype R] [Fintype T]
    [DecidableEq R] [DecidableEq T] {D : Inc R T} {A : Board (n q)}
    (h : LongPair q D) (ha : Realizes D A) : LongPair q A := by
  obtain ⟨l,t,hn,hl,ht,hi,hp⟩ := h
  obtain ⟨f,g,⟨hm,hf,hg⟩ | ⟨hm,hf,hg⟩⟩ := ha.degrees
  · refine ⟨f l,g t,mt (hm l t).mpr hn,(hf l).trans hl,(hg t).trans ht,?_,?_⟩
    · intro i
      obtain ⟨a,rfl⟩ := f.surjective i
      rw [hf, f.injective.ne_iff]
      exact hi _
    · intro p
      obtain ⟨r,rfl⟩ := g.surjective p
      rw [hg, g.injective.ne_iff]
      exact hp _
  · refine ⟨g t,f l,mt (hm l t).mpr hn,(hg t).trans ht,(hf l).trans hl,?_,?_⟩
    · intro i
      obtain ⟨p,rfl⟩ := g.surjective i
      rw [hg, g.injective.ne_iff]
      exact hp _
    · intro p
      obtain ⟨a,rfl⟩ := f.surjective p
      rw [hf, f.injective.ne_iff]
      exact hi _

theorem Frame.split_long (h : Frame q C x y) (hq : 7 ≤ q)
    (hp : Same x y U V ∨ Cross C x y U V) : LongPair q (splitFan C x y U V) := by
  obtain ⟨hl,ht,hr,hc,hd,hx⟩ := h.split_degrees U V
  have hs := fits_of_free_fan (h.split_free hp)
  have g := h.square hq
  have bound : q - 1 + 2 ≤ k q := by unfold k; omega
  refine ⟨inr none,inr none,by simp [splitFan,FanCell],hl,ht,?_,?_⟩
  · rintro (a | _ | i) hn
    · exact (hr a).le
    · exact (hn rfl).elim
    · have hb : Pack (transpose C) (fiber (piece y V) i) :=
        fun {_ _ _} ha hb h₁ h₂ => hs.cols _ _ _ (mem_transpose.mp h₁) (mem_transpose.mp h₂)
          ((mem_fiber.mp ha).trans (mem_fiber.mp hb).symm)
      exact (hd i).le.trans ((Nat.add_le_add_right (g.dual.pack_le hb) 2).trans bound)
  · rintro (p | _ | i) hn
    · exact (hc p).le
    · exact (hn rfl).elim
    · have hb : Pack C (fiber (piece x U) i) :=
        fun {_ _ _} ha hb h₁ h₂ => hs.rows _ _ _ h₁ h₂
          ((mem_fiber.mp ha).trans (mem_fiber.mp hb).symm)
      exact (hx i).le.trans ((Nat.add_le_add_right (g.pack_le hb) 2).trans bound)

theorem LongType.result {A : Board (n q)} (h : LongType q A) (hq : 7 ≤ q) :
    Free A ∧ e A = P q + 3 ∧ LongPair q A ∧ ¬ Bounded (k q) A := by
  obtain ⟨C,x,y,U,V,fr,hp,hr⟩ := h
  have hl := (fr.split_long hq hp).realize hr
  refine ⟨hr.free.mpr (fr.split_free hp), hr.marks.trans (fr.split_marks hq _ _),hl,?_⟩
  obtain ⟨l,_,_,hdeg,_⟩ := hl
  intro hb
  have := hb.1 l
  rw [hdeg, k] at this
  omega

end Grid.Classes
