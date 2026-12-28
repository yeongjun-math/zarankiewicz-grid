module

public import Grid.Large.Basic

/-! Full partners of an ordinary point, direct 15 §§4.1 and 4.6. -/

public section

namespace Grid.LargeProof

variable {q δ : ℕ} {A : Board (n q)} {i x p : Fin (n q)}

/-- If a partner uses at least two full intersections, each costs a separate
share of the row deficits. This is the contrapositive of the test in §4.1. -/
private theorem small_of_many_links (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (he : (i,p) ∉ A) (hj : J q A i + 1 < kappa A i p) :
    2 * (r q A i p : ℤ) + (avoidLines A i ∩ X q A).card ≤ (δ : ℤ) + u q A i + 2 := by
  let C := row A i \ missedPoints A p
  have hc : C.card = kappa A i p := by
    have h := hf.kappa_add_card_missed he
    have := Finset.card_sdiff_add_card_inter (row A i) (missedPoints A p)
    unfold rowDeg at h
    unfold C
    omega
  have hle : (C ∩ Y q A).card ≤ J q A i := Finset.card_le_card
    (Finset.inter_subset_inter Finset.sdiff_subset (Finset.Subset.refl _))
  have hh := Finset.card_sdiff_add_card_inter C (Y q A)
  obtain ⟨z, z', hz, hz', hne⟩ := Finset.one_lt_card_iff.mp
    (show 1 < (C \ Y q A).card by omega)
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp hz'
  obtain ⟨hiz, hzp⟩ := Finset.mem_sdiff.mp h1
  obtain ⟨hiz', hzp'⟩ := Finset.mem_sdiff.mp h3
  have hr := r_le_F hf he hiz (hb.v_eq_zero h2) hzp
  have hr' := r_le_F hf he hiz' (hb.v_eq_zero h4) hzp'
  have hs := hf.sum_F_sub_le hb hd (show ({z,z'} : Finset _) ⊆ row A i by
    simpa [Finset.insert_subset_iff] using And.intro hiz hiz')
  rw [Finset.sum_pair hne] at hs
  omega

/-- In the non-unit case the cover cannot afford two partners failing
the intersection bound. The unit case uses the joint two-partner result. -/
private theorem two_short (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ + 3 ≤ k q)
    (ht : ∀ ⦃i⦄, u q A i = 1 → Two q A i)
    (hc : ∀ ⦃i p⦄, (i,p) ∉ A → i ∈ X q A → r q A i p + 3 ≤ k q)
    (hi : i ∈ X q A) (hx : Ordinary q A i x) :
    1 < ((missedPoints A x).filter fun p => kappa A i p ≤ J q A i + 1).card := by
  have hcard := hx.card_missedPoints hf hb
  by_cases hunit : u q A i = 1
  · rw [Finset.filter_true_of_mem (fun p hp => ((ht hunit hx).2.1 hp).2.2)]
    omega
  have ht2 : 2 ≤ u q A i := by have := mem_X.mp hi; omega
  by_contra hbad
  have hparts := Finset.card_filter_add_card_filter_not (s := missedPoints A x)
    (fun p => kappa A i p ≤ J q A i + 1)
  obtain ⟨b, c, h1, h2, hne⟩ := Finset.one_lt_card_iff.mp
    (show 1 < ((missedPoints A x).filter fun p => ¬ kappa A i p ≤ J q A i + 1).card by omega)
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_filter.mp h1
  obtain ⟨hc₁, hc₂⟩ := Finset.mem_filter.mp h2
  have hrb := small_of_many_links hf hb hd (off_row hx.1 hb₁) (lt_of_not_ge hb₂)
  have hrc := small_of_many_links hf hb hd (off_row hx.1 hc₁) (lt_of_not_ge hc₂)
  have hsub : ({b,c} : Finset _) ⊆ missedPoints A x := by
    simpa [Finset.insert_subset_iff] using And.intro hb₁ hc₁
  let T := missedPoints A x \ {b,c}
  have hT : (T.card : ℤ) = u q A i - 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hne] at h
    unfold T
    omega
  have hsum : ∑ p ∈ T, (r q A i p : ℤ) ≤ (u q A i - 1) * ((k q : ℤ) - 3) := by
    rw [← hT, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    have := hc (off_row hx.1 (Finset.mem_sdiff.mp hp).1) hi
    omega
  have hcover : ((fullAvoidLines q A i).card : ℤ) ≤ ∑ p ∈ missedPoints A x, (r q A i p : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hx.cover hf
  rw [← Finset.sum_sdiff hsub, Finset.sum_pair hne] at hcover
  have hm := hf.card_fullAvoidLines hb i
  have he : 0 ≤ E q A i := le_trans (Int.natCast_nonneg _) (hb.J_le_E i)
  change ((fullAvoidLines q A i).card : ℤ) ≤ ∑ p ∈ T, (r q A i p : ℤ) +
    ((r q A i b : ℤ) + r q A i c) at hcover
  have hd' : (δ : ℤ) + 3 ≤ k q := by omega
  linarith only [hsum, hcover, hrb, hrc, ht2, he, hd', hm]

/-- Equality at a full partner with only two links puts every other
deficient row through that partner. -/
private theorem cover_deficient (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (he : (i,p) ∉ A)
    (hv : v q A p = 0) (hj : kappa A i p ≤ 2) :
    (X q A).erase i ⊆ col A p := by
  have hk := hf.kappa_add_card_missed he
  have hn := Noncollinear hf (v_eq_zero_iff.mp hv)
  have hle : (row A i ∩ missedPoints A p).card ≤ (missedPoints A p).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hsum := hd.sum_u_add_outside hb (insert i (col A p))
  rw [Finset.sum_insert (mt mem_col.mp he), ← F] at hsum
  intro j hj'
  obtain ⟨hne, hX⟩ := Finset.mem_erase.mp hj'
  by_contra hnp
  have hpos : 0 < (X q A \ insert i (col A p)).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_sdiff.mpr
      ⟨hX, fun h => hnp ((Finset.mem_insert.mp h).resolve_left hne)⟩⟩
  unfold u at hsum
  omega

/-- Direct 15 §3.3. In the full-point equality case at least three other
deficient rows through p lie outside the full avoiding pencil. -/
theorem r_bound (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ + 3 ≤ k q) (hR : 4 ≤ R q A) (hs : Saturated A)
    (hcol : ∀ ⦃i p⦄, (i,p) ∉ A → v q A p = 1 → 2 ≤ kappa A i p)
    (he : (i,p) ∉ A) (hi : i ∈ X q A) : r q A i p + 3 ≤ k q := by
  have hl : r q A i p ≤ (col A p ∩ avoidLines A i).card := Finset.card_le_card
    (Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.filter_subset _ _))
  have hk := hf.kappa_add_card_avoid he
  have hv : v q A p = (k q : ℤ) - colDeg A p := rfl
  have hn := hb.v_nonneg p
  have hj := hf.saturated_iff.mp hs i p he
  by_contra h
  have hp : v q A p = 0 := by
    by_cases ho : v q A p = 1
    · have := hcol he ho
      omega
    omega
  have hsub := cover_deficient hf hb hd hδ he hp (by omega)
  have hdj : Disjoint ((X q A).erase i) (col A p ∩ fullAvoidLines q A i) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    exact (mem_X.mp (Finset.mem_erase.mp hy).2).ne
      (u_eq_zero_iff.mpr (mem_fullAvoidLines.mp (Finset.mem_inter.mp hy').2).2).symm
  have hc := Finset.card_le_card (Finset.union_subset hsub
    (Finset.inter_subset_left (s₁ := col A p) (s₂ := fullAvoidLines q A i)))
  rw [Finset.card_union_of_disjoint hdj, Finset.card_erase_of_mem hi] at hc
  unfold R at hR
  unfold colDeg at hv
  unfold r at h
  omega

/-- In particular the case J = 1 with no deficient partners would put
two different full points on every other deficient line. -/
private theorem partner_budget (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ + 3 ≤ k q) (hR : 4 ≤ R q A)
    (ht : ∀ ⦃i⦄, u q A i = 1 → Two q A i)
    (hc : ∀ ⦃i p⦄, (i,p) ∉ A → i ∈ X q A → r q A i p + 3 ≤ k q)
    (hi : i ∈ X q A) (hx : Ordinary q A i x) :
    2 ≤ J q A i + (missedPoints A x ∩ Y q A).card := by
  obtain ⟨p, b, hp, hb', hne⟩ :=
    Finset.one_lt_card_iff.mp (two_short hf hb hd hδ ht hc hi hx)
  obtain ⟨hxp, hjp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hxb, hjb⟩ := Finset.mem_filter.mp hb'
  have hep := off_row hx.1 hxp
  have heb := off_row hx.1 hxb
  by_contra hsmall
  have hJ : 1 ≤ J q A i := by
    by_contra hz
    have hpy : p ∈ Y q A := by
      by_contra hy
      have := hf.kappa_full_lower hb hd hep (v_eq_zero_iff.mp (hb.v_eq_zero hy))
      omega
    have hby : b ∈ Y q A := by
      by_contra hy
      have := hf.kappa_full_lower hb hd heb (v_eq_zero_iff.mp (hb.v_eq_zero hy))
      omega
    exact hne (Finset.card_le_one_iff.mp
      (show (missedPoints A x ∩ Y q A).card ≤ 1 by omega)
      (Finset.mem_inter.mpr ⟨hxp, hpy⟩) (Finset.mem_inter.mpr ⟨hxb, hby⟩))
  have hdis : Disjoint (missedPoints A x) (Y q A) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  have hcp := cover_deficient hf hb hd hδ hep
    (hb.v_eq_zero (Finset.disjoint_left.mp hdis hxp)) (by omega)
  have hcb := cover_deficient hf hb hd hδ heb
    (hb.v_eq_zero (Finset.disjoint_left.mp hdis hxb)) (by omega)
  have hle := (Finset.card_le_card (Finset.subset_inter hcp hcb)).trans
    (free_iff_cols.mp hf p b hne)
  rw [Finset.card_erase_of_mem hi] at hle
  unfold R at hR
  omega

/-- Direct 15 §4.6. Two full missed points force the same mate for all clean
lines in the pencil. Count this pencil through the full point x. -/
theorem at_most_one (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hr : S q A ≤ R q A)
    (hl : k q ≤ R q A + S q A) (ht : ∀ ⦃i⦄, u q A i = 1 → Two q A i)
    (hc : ∀ ⦃i p⦄, (i,p) ∉ A → i ∈ X q A → r q A i p + 3 ≤ k q)
    {i x : Fin (n q)} (hi : i ∈ X q A) (hx : Ordinary q A i x) :
    (missedPoints A x \ Y q A).card ≤ 1 := by
  have hk : 8 ≤ k q := by unfold k; omega
  have hR : 4 ≤ R q A := by omega
  have hbudget := partner_budget hf hb hd hδ hR ht hc hi hx
  have hS := hd.S_le hb
  have hlo : k q + 1 ≤ (pencil q A i x).card + S q A := by
    have := hx.clean_other_lower hf hb
    unfold pencil
    omega
  by_contra! hmany
  obtain ⟨p, b, hp, hb', hne⟩ := Finset.one_lt_card_iff.mp hmany
  obtain ⟨hxp, hpy⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hxb, hby⟩ := Finset.mem_sdiff.mp hb'
  have hmate : ∀ j ∈ pencil q A i x, ∃ M ∈ avoidLines A j, (M,p) ∈ A ∧ (M,b) ∈ A := by
    intro j hj
    obtain ⟨hjx, hjc⟩ := Finset.mem_inter.mp hj
    obtain ⟨hfull, hclean⟩ := mem_cleanLines.mp hjc
    obtain ⟨hu, hm⟩ := CleanMate hf hb hfull hclean
    obtain ⟨M, hM⟩ := hu.exists
    have hm' := hm M hM x (mem_row.mpr (mem_col.mp (Finset.mem_erase.mp hjx).2))
    exact ⟨M, hM,
      mem_row.mp (hm' p (mem_missedPoints.mp hxp) (v_eq_zero_iff.mp (hb.v_eq_zero hpy))),
      mem_row.mp (hm' b (mem_missedPoints.mp hxb) (v_eq_zero_iff.mp (hb.v_eq_zero hby)))⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (pencil q A i x).card by omega)
  obtain ⟨M, hM, hMp, hMb⟩ := hmate j hj
  have hsub : pencil q A i x ⊆ col A x ∩ avoidLines A M := by
    intro l hl'
    obtain ⟨N, hN, hNp, hNb⟩ := hmate l hl'
    have : N = M := hf.row_eq hne hNp hNb hMp hMb
    exact Finset.mem_inter.mpr
      ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hl').1).2, this ▸ avoidLines_symm hN⟩
  have he : (M,x) ∉ A := fun h => Finset.disjoint_left.mp (mem_avoidLines.mp hM).2
    (mem_row.mpr (mem_col.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hj).1).2))
    (mem_row.mpr h)
  have him : i ≠ M := fun h => he (h ▸ mem_row.mp hx.1)
  have hcost := hd.sum_u_add_outside hb {i,M}
  rw [Finset.sum_pair him] at hcost
  have hout := Finset.card_le_card_sdiff_add_card (s := X q A) (t := {i,M})
  rw [Finset.card_pair him] at hout
  have hu : u q A i + u q A M + R q A ≤ (δ : ℤ) + 2 := by unfold R; omega
  have hle := Finset.card_le_card hsub
  have hav := hf.avoid_through (q := q) he
  rw [hx.2.1] at hav
  have hm : (row A M ∩ missedPoints A x).card ≤ (missedPoints A x).card :=
    Finset.card_le_card Finset.inter_subset_right
  have := hx.card_missedPoints hf hb
  omega

end Grid.LargeProof
