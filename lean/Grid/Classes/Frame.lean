module

public import Grid.Classes.Fan
public import Grid.Long.Join
public import Grid.Plane.Regular

/-! A plane with a marked nonincident line and point, expressed in coordinates
on the square that remains after cutting out the line and the pencil. -/

@[expose] public section
namespace Grid.Classes
open Finset Sum Long

abbrev Body (q : ℕ) := Fin (q ^ 2 - 1)
abbrev Dir (q : ℕ) := Fin (k q)
abbrev Slot (q : ℕ) := Option (Dir q)

/-- The full families X_i and Y_i are the fibers of x and y. -/
structure Frame (q : ℕ) (C : Inc (Body q) (Body q)) (x y : Body q → Dir q) : Prop where
  free : Free C
  regular : Regular q C
  fits : Fits C x y
  xsize : ∀ i, (fiber x i).card = q - 1
  ysize : ∀ i, (fiber y i).card = q - 1

variable {q : ℕ} {C : Inc (Body q) (Body q)} {x y : Body q → Dir q}

/-- Equality with the entire original plane, including the indicated L and T. -/
def IsCut (q : ℕ) (P₀ : Board (N q)) (L T : Fin (N q)) (C : Inc (Body q) (Body q))
    (x y : Body q → Dir q) : Prop :=
  ∃ f g : Axis (Body q) (Dir q) ≃ Fin (N q),
    f (inr none) = L ∧ g (inr none) = T ∧ reindex f g (fan C x y) = P₀

namespace Frame

theorem dual (h : Frame q C x y) : Frame q (transpose C) y x :=
  ⟨h.free.transpose, regular_transpose_iff.mpr h.regular,
    fits_of_free_fan (by rw [← transpose_fan]; exact (h.fits.free_fan h.free).transpose),
    h.ysize, h.xsize⟩

theorem square (h : Frame q C x y) (hq : 7 ≤ q) : Square q C :=
  ⟨hq, Fintype.card_fin _, h.free, h.regular⟩

theorem pack (h : Frame q C x y) (i : Dir q) : Pack C (fiber x i) :=
  fun {_ _ _} ha hb hp hr => h.fits.rows _ _ _ hp hr
    ((mem_fiber.mp ha).trans (mem_fiber.mp hb).symm)

/-- Every full off-diagonal block contains exactly one edge at each row. -/
theorem match_row (h : Frame q C x y) (a : Body q) (j : Dir q) (hne : x a ≠ j) :
    ∃! p, (a,p) ∈ C ∧ y p = j := by
  have hinj : Set.InjOn y (row C a) :=
    fun _ hp _ hr he => h.fits.cols a _ _ (mem_row.mp hp) (mem_row.mp hr) he
  have he : (row C a).image y = univ.erase (x a) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_erase.mpr ⟨(h.fits.gap a p (mem_row.mp hp)).symm, mem_univ _⟩
    · rw [card_image_of_injOn hinj, ← rowDeg, h.regular.1, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin, k, Nat.add_sub_cancel]
  obtain ⟨p,hp,hj⟩ := mem_image.mp (show j ∈ (row C a).image y by simp [he,hne.symm])
  exact ⟨p, ⟨mem_row.mp hp,hj⟩, fun r hr =>
    h.fits.cols a r p hr.1 (mem_row.mp hp) (hr.2.trans hj.symm)⟩

theorem match_col (h : Frame q C x y) (p : Body q) (i : Dir q) (hne : y p ≠ i) :
    ∃! a, (a,p) ∈ C ∧ x a = i := by
  simpa only [mem_transpose] using h.dual.match_row p i hne

/-- The diagonal is empty. Off the diagonal the matching is perfect on both sides. -/
theorem blocks (h : Frame q C x y) (i j : Dir q) :
    (i = j → ∀ a ∈ fiber x i, ∀ p ∈ fiber y j, (a,p) ∉ C) ∧
    (i ≠ j → (∀ a ∈ fiber x i, ∃! p, p ∈ fiber y j ∧ (a,p) ∈ C) ∧
      (∀ p ∈ fiber y j, ∃! a, a ∈ fiber x i ∧ (a,p) ∈ C)) := by
  constructor
  · rintro rfl a ha p hp hap
    exact h.fits.gap a p hap ((mem_fiber.mp ha).trans (mem_fiber.mp hp).symm)
  · intro hij
    constructor
    · intro a ha
      simpa only [mem_fiber, and_comm] using
        h.match_row a j (by rw [mem_fiber.mp ha]; exact hij)
    · intro p hp
      simpa only [mem_fiber, and_comm] using
        h.match_col p i (by rw [mem_fiber.mp hp]; exact hij.symm)

/-- Complete the frame, with the cuts still identifiable in the resulting plane. -/
theorem to_plane (h : Frame q C x y) (hq : 7 ≤ q) :
    ∃ (P₀ : Board (N q)) (L T : Fin (N q)), Plane q P₀ ∧ (L,T) ∉ P₀ ∧
      IsCut q P₀ L T C x y := by
  have hc : Fintype.card (Axis (Body q) (Dir q)) = N q := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, k, N]
    have : 0 < q ^ 2 := Nat.pow_pos (by omega)
    omega
  let f := Fintype.equivFinOfCardEq hc
  have hr : Regular (k q) (fan C x y) := by
    constructor
    · rintro (a | _ | i)
      · rw [fan_row_old, h.regular.1, k]
      · rw [fan_row_last, Fintype.card_fin]
      · rw [fan_row_pair, h.ysize, k]; omega
    · rintro (p | _ | i)
      · rw [fan_col_old, h.regular.2, k]
      · rw [fan_col_last, Fintype.card_fin]
      · rw [fan_col_pair, h.xsize, k]; omega
  refine ⟨_, _, _, plane_reindex f f hr (h.fits.free_fan h.free),
    ?_, f, f, rfl, rfl, rfl⟩
  simp [FanCell]

/-- A piece cannot contain elements of two full directions. -/
theorem refines {b d : Body q → Slot q} (h : Frame q C x y) (hq : 7 ≤ q)
    (hs : Fits C b d) : ∀ a a', b a = b a' → x a = x a' := by
  intro a a' he
  have hp : a' ∈ apart C a := mem_apart.mpr (by
    by_cases e : a = a'
    · exact .inl e
    · exact .inr fun p ha ha' => e (hs.rows a a' p ha ha' he))
  rw [← (h.square hq).eq_apart (h.pack (x a)) (h.xsize _) (mem_fiber.mpr rfl)] at hp
  exact (mem_fiber.mp hp).symm

end Frame

/-- Recover matched *full* labels from the S24 regrouping of the original row pieces.
A column misses at least one direction since its degree is q. Disjointness of the
sets of omitted columns makes that direction unique. -/
theorem frame_of_pieces {b d : Body q → Slot q} (g : Square q C) (s : Fits C b d) :
    ∃ x y, Frame q C x y := by
  have sep (i) : Pack C (fiber b i) := fun {_ _ _} ha hb hp hr =>
    s.rows _ _ _ hp hr ((mem_fiber.mp ha).trans (mem_fiber.mp hb).symm)
  obtain ⟨x,hx,hpack⟩ := g.regroup_rows sep (by
    rw [Fintype.card_option, Fintype.card_fin, k])
  have missing (p : Body q) : ∃ i, p ∈ holes C (fiber x i) := by
    have lt : ((col C p).image x).card < (univ : Finset (Dir q)).card := by
      rw [card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans_eq (g.reg.2 p))
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card lt
    exact ⟨i,mem_holes.mpr fun a ha hap => hi
      (mem_image.mpr ⟨a,mem_col.mpr hap,mem_fiber.mp ha⟩)⟩
  obtain ⟨y,hy⟩ := Classical.skolem.mp missing
  have eq (i) : fiber y i = holes C (fiber x i) := by
    ext p
    rw [mem_fiber]
    constructor
    · rintro rfl
      exact hy p
    · intro hp
      by_contra hn
      exact disjoint_left.mp (g.holes_disjoint (hpack _) (hx _) (hpack _) (hx _)
        (disjoint_fibers x hn)) (hy p) hp
  refine ⟨x,y,g.free,g.reg,⟨?_,?_,?_⟩,hx,fun i => by rw [eq, g.card_holes (hpack _) (hx _)]⟩
  · exact fun a a' p ha ha' h => hpack _ (mem_fiber.mpr h) (mem_fiber.mpr rfl) ha ha'
  · intro a p r hp hr e
    have hp' := hy p
    rw [e] at hp'
    exact g.pack_holes (hpack _) (hx _) hp' (hy r) (mem_transpose.mpr hp) (mem_transpose.mpr hr)
  · exact fun a p hap h => mem_holes.mp (hy p) a (mem_fiber.mpr h) hap

end Grid.Classes
