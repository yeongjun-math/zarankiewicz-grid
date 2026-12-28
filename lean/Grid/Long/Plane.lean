module

public import Grid.Long.Degrees
public import Grid.Long.Extend
public import Grid.Long.Join
public import Grid.Long.Limit

/-! Recover the two partitions and complete the regular square to an N-board. -/

public section
namespace Grid.Long
open Finset

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X] {A : Inc X X}

/-- The k full classes have disjoint complements of size q−1. Their total
size is the number of columns, so the complements give the second labeling. -/
theorem Square.plane_of_full (g : Square q A) (x : X → Fin (k q))
    (hx : ∀ i, (fiber x i).card = q - 1) (sep : ∀ i, Pack A (fiber x i)) :
    HasPlane q := by
  let Y := fun i => holes A (fiber x i)
  have hy (i) : (Y i).card = q - 1 := g.card_holes (sep i) (hx i)
  have hd : (↑(univ : Finset (Fin (k q))) : Set (Fin (k q))).PairwiseDisjoint Y := by
    intro i _ j _ hij
    exact g.holes_disjoint (sep i) (hx i) (sep j) (hx j) (disjoint_fibers x hij)
  have cover : univ.biUnion Y = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, g.size, card_biUnion hd, sum_const_nat (fun i _ => hy i),
      card_univ, Fintype.card_fin, k, Nat.mul_sub, Nat.mul_one, Nat.add_mul,
      Nat.one_mul, ← Nat.pow_two]
    omega
  have hall (p : X) : ∃ i, p ∈ Y i := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (show p ∈ univ.biUnion Y by rw [cover]; simp)
    exact ⟨i, hi⟩
  obtain ⟨y, hmem⟩ := Classical.skolem.mp hall
  have heq (i) : fiber y i = Y i := by
    ext p
    rw [mem_fiber]
    constructor
    · intro h
      rw [← h]
      exact hmem p
    · intro hp
      by_contra hn
      exact disjoint_left.mp (hd (mem_univ (y p)) (mem_univ i) hn) (hmem p) hp
  refine extend_plane g.order g.size g.size (Fintype.card_fin _) g.free g.reg x y hx ?_ ?_ ?_ ?_
  · intro i
    change (fiber y i).card = _
    rw [heq, hy]
  · intro a b p hap hbp hab
    exact sep (x b) (mem_fiber.mpr hab) (mem_fiber.mpr rfl) hap hbp
  · intro a p r hap har hpr
    have hp := hmem p
    rw [hpr] at hp
    exact g.pack_holes (sep (y r)) (hx (y r)) hp (hmem r)
      (mem_transpose.mpr hap) (mem_transpose.mpr har)
  · intro a p hap h
    exact mem_holes.mp (hmem p) a (mem_fiber.mpr h) hap

/-- DV1 gives the equality block. Only the subsequent deletion step in
regular_core uses DV2minus. No partition or plane is supplied as input. -/
theorem plane_of_bounds {B : Board (n q)} (hq : 7 ≤ q) (dv : DV1 q) (minus : DV2minus q)
    (hf : Free B) (he : P q + 3 ≤ e B) (hu : ¬ Bounded (k q) B) : HasPlane q := by
  obtain ⟨_, D, hD, hm, c, hc⟩ := block_of_unbounded hq dv hf he hu
  obtain ⟨C, hC, hr, d, hd⟩ := regular_core hq minus hD hm c hc
  have g : Square q C := ⟨hq, Fintype.card_fin _, hC, hr⟩
  have sep (i) : Pack C (fiber d i) := by
    intro a b p ha hb hap hbp
    exact hd a b p hap hbp ((mem_fiber.mp ha).trans (mem_fiber.mp hb).symm)
  obtain ⟨x, hx, hs⟩ := g.regroup_rows sep (Fintype.card_fin _)
  exact g.plane_of_full x hx hs

end Grid.Long
