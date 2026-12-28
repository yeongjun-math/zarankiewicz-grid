module

public import Grid.Small.Marker

/-! Direct 14 §4.2. The unit-defect equality left open by the strict cover bound. -/

public section

namespace Grid.Small

open Finset
variable {q δ : ℕ} {A : Board (n q)} {i x y p : Fin (n q)}

/-- If the intersection were empty, a point p of a missed pair would determine
the whole pair. At least two of the four full avoiders miss p and therefore
must both contain the second point. -/
private theorem pair_subset (hf : Free A) (hb : Bounded (k q) A)
    (ht : u q A i = 1) (hM : (fullAvoidLines q A i).card = 4)
    (hn : (commonMissed q A i).card = 0)
    (hx : Ordinary q A i x) (hy : Ordinary q A i y)
    (hxp : p ∈ missedPoints A x) (hyp : p ∈ missedPoints A y) :
    missedPoints A x ⊆ missedPoints A y := by
  have hp : (col A p ∩ fullAvoidLines q A i).card ≤ 2 := by
    by_contra h
    have hm := hf.mem_common_of_many hb (i := i) (p := p) (by omega)
    have := card_pos.mpr ⟨p, hm⟩
    omega
  let L := fullAvoidLines q A i \ col A p
  have hL : 1 < L.card := by
    have h := card_sdiff_add_card_inter (fullAvoidLines q A i) (col A p)
    rw [inter_comm] at h
    unfold L
    omega
  have hit (z) (hz : Ordinary q A i z) (j) (hj : j ∈ L) :
      ∃ r ∈ (missedPoints A z).erase p, r ∈ row A j := by
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hj
    obtain ⟨r, hr, hjr⟩ := hz.hit hf ha
    exact ⟨r, mem_erase.mpr ⟨fun e => hn (mem_col.mpr (mem_row.mp (e ▸ hjr))), hr⟩, hjr⟩
  intro r hr
  by_cases he : r = p
  · rwa [he]
  have hsub : L ⊆ col A r := by
    intro j hj
    obtain ⟨s, hs, hjs⟩ := hit x hx j hj
    have hc : ((missedPoints A x).erase p).card ≤ 1 := by
      rw [card_erase_of_mem hxp]
      have := hx.card_missedPoints hf hb
      omega
    have hes := card_le_one_iff.mp hc hs (mem_erase.mpr ⟨he, hr⟩)
    exact mem_col.mpr (mem_row.mp (hes ▸ hjs))
  by_contra hry
  have hle := hf.pencil_le (P := (missedPoints A y).erase p) hsub
    (fun h => hry (mem_erase.mp h).2) (hit y hy)
  rw [card_erase_of_mem hyp] at hle
  have := hy.card_missedPoints hf hb
  omega

/-- A full point outside a deficient line lies on at least two clean lines,
so it cannot be missed by two distinct ordinary points of that line. -/
private theorem shared_deficient (h : Hyp q A δ)
    (hu : ∀ N, (avoidLines A N ∩ cleanLines q A).card ≤ 1)
    (hi : i ∈ X q A) (hx : Ordinary q A i x) (hy : Ordinary q A i y) (hne : x ≠ y)
    (hxp : p ∈ missedPoints A x) (hyp : p ∈ missedPoints A y) : p ∈ Y q A := by
  by_contra hn
  have hsub : col A p ∩ cleanLines q A ⊆ avoidLines A i ∩ cleanLines q A :=
    fun _ hl => mem_inter.mpr ⟨avoid_of_two h hx hy hne hxp hyp hl, (mem_inter.mp hl).2⟩
  have ha : col A p ∩ X q A ⊆ (X q A).erase i := by
    intro j hj
    obtain ⟨hjp, hX⟩ := mem_inter.mp hj
    exact mem_erase.mpr ⟨fun he => (mem_missedPoints.mp hxp).2 i
      (mem_row.mp hx.1) (mem_col.mp (he ▸ hjp)), hX⟩
  have hc := (card_le_card hsub).trans (hu i)
  have hcount := card_le_card ha
  rw [card_erase_of_mem hi] at hcount
  have hpos := card_pos.mpr ⟨i, hi⟩
  have hcl := h.clean_lower (h.bound.v_eq_zero hn)
  have hsmall := h.small
  unfold a at hcl
  unfold R at hsmall
  omega

/-- The four full avoiders in direct 14 §4.2. Each ordinary point misses some
deficient point. With no common missed point, two ordinary points missing
the same deficient point would miss the same pair. Both points of this pair
would be deficient, exhausting Y and forcing the pair at every ordinary point. -/
theorem Hyp.boundary_lower (h : Hyp q A δ)
    (hm : ∀ i x, Ordinary q A i x → (missedPoints A x \ Y q A).card ≤ 1)
    (hu : ∀ N, (avoidLines A N ∩ cleanLines q A).card ≤ 1)
    (ht : u q A i = 1) (hw : (avoidLines A i ∩ X q A).card = k q - 4) (he : E q A i = 0) :
    u q A i ≤ ((commonMissed q A i).card : ℤ) := by
  have hi : i ∈ X q A := mem_X.mpr (by omega)
  have hk := h.k_min
  have hR : R q A = k q - 3 := by
    have hsub : avoidLines A i ∩ X q A ⊆ (X q A).erase i := by
      intro j hj
      obtain ⟨ha, hX⟩ := mem_inter.mp hj
      exact mem_erase.mpr ⟨(mem_avoidLines.mp ha).1.symm, hX⟩
    have hwR := card_le_card hsub
    rw [hw, card_erase_of_mem hi] at hwR
    have hle := h.defect.R_le h.bound
    have := h.upper
    unfold R at hle ⊢
    omega
  have hS : (Y q A).card ≤ 2 := by
    have := h.small
    change S q A ≤ 2
    omega
  have hH : k q - 1 ≤ (ordinaryPoints q A i).card := by
    have := h.ordinary_def hi
    have := h.bound.J_le_E i
    omega
  have hM : (fullAvoidLines q A i).card = 4 := by
    have hc := h.free.card_fullAvoidLines h.bound i
    rw [ht, mul_one] at hc
    omega
  by_contra hlt
  have hn : (commonMissed q A i).card = 0 := by omega
  have hhit (x) (hx : Ordinary q A i x) : ∃ p ∈ Y q A, p ∈ missedPoints A x := by
    have := hx.card_missedPoints h.free h.bound
    have := hm i x hx
    have := card_sdiff_add_card_inter (missedPoints A x) (Y q A)
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (missedPoints A x ∩ Y q A).card by omega)
    exact ⟨p, (mem_inter.mp hp).2, (mem_inter.mp hp).1⟩
  let B := fun p => (ordinaryPoints q A i).filter fun x => p ∈ missedPoints A x
  have hsub : ordinaryPoints q A i ⊆ (Y q A).biUnion B := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := hhit x (mem_ordinaryPoints.mp hx)
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hx, hxp⟩⟩
  have hB : ∀ p ∈ Y q A, (B p).card ≤ 1 := by
    intro p _
    apply card_le_one_iff.mpr
    intro x y hxB hyB
    obtain ⟨hxo, hxp⟩ := mem_filter.mp hxB
    obtain ⟨hyo, hyp⟩ := mem_filter.mp hyB
    have hx := mem_ordinaryPoints.mp hxo
    have hy := mem_ordinaryPoints.mp hyo
    by_contra hne
    have hxy := pair_subset h.free h.bound ht hM hn hx hy hxp hyp
    have heq : missedPoints A x = Y q A := by
      apply eq_of_subset_of_card_le
      · exact fun _ hr => shared_deficient h hu hi hx hy hne hr (hxy hr)
      · have := hx.card_missedPoints h.free h.bound
        omega
    have hpC : p ∈ commonMissed q A i := by
      apply mem_commonMissed.mpr
      intro z hz
      obtain ⟨r, hr, hzr⟩ := hhit z hz
      rw [← heq] at hr
      exact pair_subset h.free h.bound ht hM hn hx hz hr hzr hxp
    have := card_pos.mpr ⟨p, hpC⟩
    omega
  have hle := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hB)
  omega

/-- The strict cover estimate and its one equality case give (4), lower bound. -/
theorem Hyp.common_lower (h : Hyp q A δ)
    (hm : ∀ i x, Ordinary q A i x → (missedPoints A x \ Y q A).card ≤ 1)
    (hu : ∀ N, (avoidLines A N ∩ cleanLines q A).card ≤ 1)
    (i) : u q A i ≤ ((commonMissed q A i).card : ℤ) := by
  by_cases hi : i ∈ X q A
  · have hk := h.k_min
    have hupp := h.upper
    by_cases hw : ((avoidLines A i ∩ X q A).card : ℤ) < (k q : ℤ) - 4 + E q A i
    · have := h.small
      have := h.order
      have := h.drow i hi
      exact h.free.common_lower h.bound h.defect (by omega) (by omega) hw
    · have hsum := h.free.sum_F_sub_le h.bound h.defect (empty_subset (row A i))
      rw [sum_empty, zero_add] at hsum
      have := mem_X.mp hi
      have := h.bound.J_le_E i
      exact h.boundary_lower hm hu (by omega) (by omega) (by omega)
  · rw [h.bound.u_eq_zero hi]
    omega

end Grid.Small
