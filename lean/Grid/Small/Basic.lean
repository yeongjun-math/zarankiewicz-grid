module

public import Grid.Local.Intersection

/-! Direct 14 §§1–2. The order of the axes is fixed throughout. -/

public section

namespace Grid.Small

/-- The actual deficit and the hypotheses for the small-sum case. -/
structure Hyp (q : ℕ) (A : Board (n q)) (δ : ℕ) : Prop where
  hq : 7 ≤ q
  free : Free A
  bound : Bounded (k q) A
  defect : Defect q A δ
  lower : 1 ≤ δ
  upper : δ + 3 ≤ k q
  order : S q A ≤ R q A
  small : R q A + S q A < k q
  drow : Drow q A

namespace Hyp

variable {q δ : ℕ} {A : Board (n q)} {i j p : Fin (n q)} (h : Hyp q A δ)
include h

theorem k_min : 8 ≤ k q := Nat.succ_le_succ h.hq

theorem gap : S q A + 5 ≤ k q := by
  have := h.k_min
  have := h.order
  have := h.small
  omega

/-- The lower bound for ordinary points includes deficient lines avoiding i. -/
theorem ordinary_def (hi : i ∈ X q A) :
    (k q : ℤ) - R q A - u q A i - J q A i + 1 + (avoidLines A i ∩ X q A).card ≤
      ((ordinaryPoints q A i).card : ℤ) := by
  have hl := h.free.ordinary_lower h.bound i
  have he : ((X q A).erase i).card + 1 = R q A := Finset.card_erase_add_one hi
  unfold u
  omega

theorem ordinary_two (hi : i ∈ X q A) : 2 ≤ (ordinaryPoints q A i).card := by
  have := h.ordinary_def hi
  have := h.small
  have := h.drow i hi
  omega

/-- Removing two distinct deficient lines leaves at least R−2 units of deficit. -/
theorem two_def (hi : i ∈ X q A) (hj : j ∈ X q A) (hne : i ≠ j) :
    u q A i + u q A j + R q A ≤ (δ : ℤ) + 2 := by
  have hd := h.defect.sum_u_add_outside h.bound {i, j}
  have hn : i ∉ ({j} : Finset _) := by simpa using hne
  rw [Finset.sum_insert hn, Finset.sum_singleton] at hd
  have hs : ({i, j} : Finset _) ⊆ X q A := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have hc := Finset.card_sdiff_add_card_eq_card hs
  rw [Finset.card_insert_of_notMem hn, Finset.card_singleton] at hc
  unfold R
  omega

/-- A full point need not lie on a deficient line. Charge every nonclean full
line through it to a distinct deficient point. -/
theorem clean_lower (hp : v q A p = 0) :
    k q ≤ (col A p ∩ cleanLines q A).card + a q A p + S q A := by
  let L := col A p \ X q A
  have hbad : (L \ cleanLines q A).card ≤ (Y q A).card := by
    apply h.free.pencil_le (Finset.sdiff_subset.trans (show L ⊆ col A p from Finset.sdiff_subset))
      (fun hY => (mem_Y.mp hY).ne hp.symm)
    intro j hj
    obtain ⟨hl, hn⟩ := Finset.mem_sdiff.mp hj
    have hf := u_eq_zero_iff.mp (h.bound.u_eq_zero (Finset.mem_sdiff.mp hl).2)
    have hJ : J q A j ≠ 0 := fun hz => hn (mem_cleanLines.mpr ⟨hf, hz⟩)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hJ)
    exact ⟨x, (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩
  have hc := Finset.card_sdiff_add_card_inter L (cleanLines q A)
  have hL : L.card + a q A p = k q :=
    (Finset.card_sdiff_add_card_inter (col A p) (X q A)).trans (v_eq_zero_iff.mp hp)
  have hle : (L ∩ cleanLines q A).card ≤ (col A p ∩ cleanLines q A).card :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset (Finset.Subset.refl _))
  unfold S
  omega

end Hyp
end Grid.Small
