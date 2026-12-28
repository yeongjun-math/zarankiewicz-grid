module

public import Grid.Small.Few
public import Grid.Small.Ordinary
public import Grid.Small.Two
public import Grid.Small.Marker

/-! Direct 14 §§3.3–3.4. Two or more missed full points force two
deficient lines with mutually avoiding families of clean lines. -/

public section

namespace Grid.Small.Hyp

variable {q δ : ℕ} {A : Board (n q)} {i j x : Fin (n q)} (h : Hyp q A δ)
include h

/-- The full points missed by x include every ordinary point of the mate. -/
theorem missed_mate (hx : Ordinary q A i x)
    (hm : (col A x).erase i ∩ cleanLines q A ⊆ avoidLines A j) :
    ordinaryPoints q A j ⊆ missedPoints A x \ Y q A := by
  intro y hy
  have ho := mem_ordinaryPoints.mp hy
  refine Finset.mem_sdiff.mpr ⟨?_, fun hY => (mem_Y.mp hY).ne ho.2.1.symm⟩
  by_contra hn
  have := h.cost hm ho.1 ho.2.1 hn
  have := h.few ho
  have := hx.clean_other_lower h.free h.bound
  omega

/-- This includes the case of a full row. -/
theorem ordinary (i) : 2 ≤ (ordinaryPoints q A i).card := by
  apply h.all_two _ i
  intro l y hy hl
  obtain ⟨m, hm⟩ := h.mate hy hl
  exact ⟨m, h.mate_def hy hl hm, (h.missed_mate hy hm).trans Finset.sdiff_subset⟩

/-- If all ordinary pencils of i avoid j, the reverse direction follows
from two ordinary points of i missed by each ordinary point of j. -/
private theorem reverse_pencils
    (hij : ∀ z, Ordinary q A i z → (col A z).erase i ∩ cleanLines q A ⊆ avoidLines A j)
    (y) (hy : Ordinary q A j y) : (col A y).erase j ∩ cleanLines q A ⊆ avoidLines A i := by
  obtain ⟨z, hz, w, hw, hne⟩ := Finset.one_lt_card.mp (h.ordinary i)
  have hm (r) (hr : r ∈ ordinaryPoints q A i) : y ∈ missedPoints A r :=
    (Finset.mem_sdiff.mp (h.missed_mate (mem_ordinaryPoints.mp hr)
      (hij r (mem_ordinaryPoints.mp hr)) (mem_ordinaryPoints.mpr hy))).1
  intro l hl
  obtain ⟨hly, hc⟩ := Finset.mem_inter.mp hl
  exact avoid_of_two h (mem_ordinaryPoints.mp hz) (mem_ordinaryPoints.mp hw) hne
    (hm z hz) (hm w hw) (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hly).2, hc⟩)

/-- Direct 14 §3. With three missed full points use the intersection bound.
With exactly two, first construct the reverse pencils on the mate. -/
theorem at_most_one (i x) (hx : Ordinary q A i x) : (missedPoints A x \ Y q A).card ≤ 1 := by
  by_contra hn
  have hl : 2 ≤ (missedPoints A x \ Y q A).card := by omega
  have hi : i ∈ X q A := by
    have := hl.trans (Finset.card_le_card Finset.sdiff_subset)
    have := hx.card_missedPoints h.free h.bound
    exact mem_X.mpr (by omega)
  obtain ⟨j, hm⟩ := h.mate hx hl
  have hj := h.mate_def hx hl hm
  have hne := h.mate_ne hx hm
  by_cases ht : 3 ≤ (missedPoints A x \ Y q A).card
  · have hij := fun z (hz : Ordinary q A i z) => h.propagate hx ht hm hz
    exact h.no_mutual hi hj hne hij (h.reverse_pencils hij)
  have he : missedPoints A x \ Y q A = ordinaryPoints q A j :=
    (Finset.eq_of_subset_of_card_le (h.missed_mate hx hm) (by have := h.ordinary j; omega)).symm
  have hji (y) (hy : Ordinary q A j y) : (col A y).erase j ∩ cleanLines q A ⊆ avoidLines A i := by
    have hly := h.two_misses h.ordinary hx (by omega) hm hi hj he hy
    obtain ⟨l, hyl⟩ := h.mate hy hly
    have hxmiss : x ∈ missedPoints A y \ Y q A := by
      have hyx := (Finset.mem_sdiff.mp (h.missed_mate hx hm (mem_ordinaryPoints.mpr hy))).1
      exact Finset.mem_sdiff.mpr ⟨mem_missedPoints.mpr (mem_missedPoints.mp hyx).symm,
        fun hY => (mem_Y.mp hY).ne hx.2.1.symm⟩
    have hli : l = i := by
      by_contra hli
      exact hx.2.2 l (h.mate_def hy hly hyl) hli (h.contains hy hyl hxmiss)
    exact hli ▸ hyl
  exact h.no_mutual hi hj hne (h.reverse_pencils hji) hji

end Grid.Small.Hyp
