module

public import Grid.Exception.Counts
public import Grid.Exception.Reverse
public import Grid.Exception.Single
public import Grid.Exception.Double

/-! The two support sizes in direct 16 I §3, with the original row fixed. -/

public section

namespace Grid.Violation

variable {q δ : ℕ} {A : Board (n q)} {i x : Fin (n q)}

/-- In the singleton case all full points of i are ordinary. Their mates
are full, so (3) forces equality throughout and exactly three points on i. -/
theorem one_row (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hpos : 1 ≤ δ) (hub : δ + 3 ≤ k q) (hrs : S q A ≤ R q A)
    (hi : i ∈ X q A) (hbad : (S q A : ℤ) < u q A i + J q A i) (hR : R q A = 1) :
    δ = k q - 3 ∧ S q A = 1 ∧ ∃ s : SplitData q A, s.i = i := by
  have hs : S q A = 1 := by
    have hlow : 0 < S q A := by
      by_contra hn
      have he : Y q A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
      have h := hd.sum_Y hb
      rw [he, Finset.sum_empty] at h
      omega
    omega
  have only : ∀ j ∈ X q A, j = i := fun _ hj => Finset.card_le_one_iff.mp hR.le hj hi
  have heach : ∀ x ∈ fullRow q A i,
      δ = k q - 3 ∧ u q A i = (k q : ℤ) - 3 ∧ J q A i = 0 ∧
      ∃ N, x ∉ row A N ∧ Avoids q A x N ∧ J q A N = 1 ∧
        eta q A i N = 1 ∧ missedPoints A x \ Y q A = fullRow q A N \ fullRow q A i := by
    intro x hx
    obtain ⟨N, hxN, ha, hm⟩ := point_mate hf hb hd hub hi hbad hx
    obtain ⟨hxi, hxy⟩ := Finset.mem_sdiff.mp hx
    have hne : i ≠ N := fun he => hxN (he ▸ hxi)
    have ho : Ordinary q A i x := ⟨hxi, hb.v_eq_zero hxy,
      fun j hj hji => (hji (only j hj)).elim⟩
    have hc := mate_count hf ho.2.1 hm
    rw [ho.F_eq hb, hb.u_eq_zero (fun h => hne (only N h).symm)] at hc
    have := hd.u_add_R_le hb i
    have := J_le q A N
    obtain ⟨he, hj⟩ := pair_inter (q := q) hf hne
    exact ⟨by omega, by omega, by omega, N, hxN, ha, by omega, by omega, hm⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (fullRow q A i).card from
    lt_of_lt_of_le (by omega) (full_lower hb hd hub hrs i))
  obtain ⟨he, ht, hj, _⟩ := heach x hx
  refine ⟨he, hs, single hq hf hb (he ▸ hd) hi hR hs ht hj ?_⟩
  intro y hy
  exact (heach y (Finset.mem_sdiff.mpr
    ⟨hy, Finset.disjoint_left.mp (J_eq_zero_iff.mp hj) hy⟩)).2.2.2

private theorem ordinary_K (hf : Free A) (hb : Bounded (k q) A) (hx : Ordinary q A i x) :
    k q ≤ K q A x + 1 + S q A := by
  have h := hx.clean_other_lower hf hb
  have hl : ((col A x).erase i ∩ cleanLines q A).card ≤ K q A x :=
    Finset.card_le_card (Finset.inter_subset_inter (Finset.erase_subset _ _) (Finset.Subset.refl _))
  omega

/-- For R ≥ 2 the common missed set loses at most one of the points
missed by x. Two full points remain and determine the common line N. -/
theorem common_mate (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hub : δ + 3 ≤ k q) (hrs : S q A ≤ R q A)
    (hi : i ∈ X q A) (hbad : (S q A : ℤ) < u q A i + J q A i) (hR : 2 ≤ R q A) :
    ∃ N, i ≠ N ∧ N ∈ X q A ∧ ∀ x, Ordinary q A i x →
      missedPoints A x \ Y q A = fullRow q A N \ fullRow q A i := by
  obtain ⟨x, hx', y, hy', hxy⟩ := Finset.one_lt_card.mp (ordinary_lower hf hb hd hub hrs hi hbad)
  have hx := mem_ordinaryPoints.mp hx'
  have hy := mem_ordinaryPoints.mp hy'
  have ht := hd.u_add_R_le hb i
  obtain ⟨htl, hxm⟩ := ordinary_bounds hf hb hd hub hi hbad hx
  have hc := hf.common_lower_of_deficient hb hd hub hi (by omega) (.inl (by omega))
  let C := commonMissed q A i \ Y q A
  have hcard : 2 ≤ C.card := by
    have hmiss := hx.card_missedPoints hf hb
    have hp := Finset.card_sdiff_add_card_inter (missedPoints A x) (Y q A)
    have hc' := Finset.card_sdiff_add_card_inter (commonMissed q A i) (Y q A)
    have := Finset.card_le_card (Finset.inter_subset_inter hx.common_subset
      (Finset.Subset.refl (Y q A)))
    unfold C
    omega
  have on_line : ∀ z, Ordinary q A i z → ∃ N, C ⊆ row A N ∧ Avoids q A z N ∧
      missedPoints A z \ Y q A = fullRow q A N \ fullRow q A i := by
    intro z hz
    obtain ⟨N, _, ha, hm⟩ := point_mate hf hb hd hub hi hbad (ordinary_full hz)
    refine ⟨N, ?_, ha, hm⟩
    intro p hp
    obtain ⟨hc, hy⟩ := Finset.mem_sdiff.mp hp
    have hm' := Finset.mem_sdiff.mpr ⟨hz.common_subset hc, hy⟩
    rw [hm] at hm'
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm').1).1
  obtain ⟨N, hN, ha, hmx⟩ := on_line x hx
  have same : ∀ z, Ordinary q A i z → Avoids q A z N ∧
      missedPoints A z \ Y q A = fullRow q A N \ fullRow q A i := by
    intro z hz
    obtain ⟨M, hM, haz, hmz⟩ := on_line z hz
    have he : M = N := by
      by_contra hne
      have := (Finset.card_le_card (Finset.subset_inter hM hN)).trans (hf M N hne)
      omega
    exact he ▸ And.intro haz hmz
  refine ⟨N, ?_, ?_, fun z hz => (same z hz).2⟩
  · intro he
    rw [he, Finset.sdiff_self] at hmx
    rw [hmx, Finset.card_empty] at hxm
    omega
  · by_contra hn
    have := two_pencils hf hb hd hi hx.1 hy.1 hxy ha (same y hy).1 (hb.u_eq_zero hn)
    have := ordinary_K hf hb hx
    have := ordinary_K hf hb hy
    omega

/-- Count from both ends of the deficient pair. The full intersection
indicator must be one, both J's are one, and the pair exhausts the deficit. -/
theorem many_rows (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hub : δ + 3 ≤ k q) (hrs : S q A ≤ R q A)
    (hi : i ∈ X q A) (hbad : (S q A : ℤ) < u q A i + J q A i) (hR : 2 ≤ R q A) :
    δ = k q - 3 ∧ R q A = 2 ∧ S q A = 2 ∧ ∃ s : SplitData q A, s.i = i := by
  have ho := ordinary_lower hf hb hd hub hrs hi hbad
  obtain ⟨x, hx', _⟩ := Finset.one_lt_card.mp ho
  have hx := mem_ordinaryPoints.mp hx'
  obtain ⟨N, hne, hn, hm⟩ := common_mate hf hb hd hub hrs hi hbad hR
  have hsize := (ordinary_bounds hf hb hd hub hi hbad hx).2
  rw [hm x hx] at hsize
  have he := mate_count hf hx.2.1 (hm x hx)
  rw [hx.F_eq hb] at he
  obtain ⟨he₁, he₂⟩ := pair_inter (q := q) hf hne
  have := hd.u_add_R_le hb i
  have hlower : (S q A : ℤ) ≤ u q A N + J q A N := by omega
  have hr := reverse_bound hf hb hd hub hi hn hne ho hsize hlower hm
  have hdif := full_diff q A N i
  have es : eta q A N i = eta q A i N := by rw [eta, eta, Finset.inter_comm]
  rw [es] at hdif
  obtain ⟨hp, hb'⟩ := pair_budget hb hd hne
  have heq : δ = k q - 3 := by omega
  have hR' : R q A = 2 := by omega
  have hS : S q A = 2 := by omega
  refine ⟨heq, hR', hS, double hq hf hb (heq ▸ hd) hi hn hne hR' hS ?_ ?_ ?_ ?_ hm⟩
  all_goals omega

end Grid.Violation
