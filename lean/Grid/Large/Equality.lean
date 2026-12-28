module

public import Grid.Large.Link
public import Grid.Large.Pencil
public import Grid.Large.Rigid
public import Grid.Large.Triple

/-! Direct 15 §6.3, (24) and (25). The available slack k − 3 − δ
is retained until equality forces its vanishing. -/

namespace Grid.LargeProof
open Finset

variable {q δ : ℕ} {A : Board (n q)} {i M x p b : Fin (n q)}

private def cost (q : ℕ) (A : Board (n q)) (i p : Fin (n q)) : ℤ :=
  (k q : ℤ) - 2 - v q A p - kappa A i p - E q A i

private theorem outside_budget (s : Setup q A δ) (he : (i,p) ∉ A) :
    E q A i + v q A p + S q A ≤ (δ : ℤ) + J q A i + 1 := by
  have hd := s.hd.sum_v_add_outside s.hb (insert p (row A i))
  rw [sum_insert (mt mem_row.mp he), ← E] at hd
  have hc := card_sdiff_add_card_inter (Y q A) (row A i)
  rw [inter_comm] at hc
  have heq : Y q A \ insert p (row A i) = (Y q A \ row A i) \ {p} := by
    ext
    simp only [mem_sdiff, mem_singleton, mem_insert, not_or, and_comm, and_left_comm]
  rw [heq] at hd
  have hl := card_le_card_sdiff_add_card (s := Y q A \ row A i) (t := {p})
  rw [card_singleton] at hl
  unfold J S
  omega

private theorem not_neg (s : Setup q A δ) (hi : u q A i = 1)
    (hx : Ordinary q A i x) (hp : p ∈ missedPoints A x) : p ∉ negPts q A i := by
  have h := ((s.ht hi hx).2.1 hp).1
  have hl : r q A i p ≤ (col A p ∩ avoidLines A i).card := card_le_card
    (inter_subset_inter (Finset.Subset.refl _) (filter_subset _ _))
  intro hn
  have := (mem_filter.mp hn).2
  omega

private theorem pair_card (s : Setup q A δ) (hi : u q A i = 1)
    (hx : Ordinary q A i x) : (missedPoints A x).card = 2 := by
  have := hx.card_missedPoints s.hf s.hb
  omega

/-- Only negative terms outside both partners can pay for full links. -/
private theorem cost_bounds (s : Setup q A δ) (h : BothDef q A) (hi : u q A i = 1)
    (hx : Ordinary q A i x) (hp : p ∈ missedPoints A x) :
    (S q A : ℤ) - 2 * J q A i - 1 ≤ cost q A i p ∧
    ((fullLinks q A i p).card : ℤ) * cost q A i p ≤ (S q A : ℤ) - J q A i - 2 := by
  have he := off_row hx.1 hp
  constructor
  · have hκ := ((s.ht hi hx).2.1 hp).2.2
    have hd := outside_budget s he
    have hδ := s.hδ
    unfold cost
    omega
  have hL := v1_sum s.hf s.hb hi he (not_neg s hi hx hp)
    (L := fullLinks q A i p) sdiff_subset
  rw [sum_eq_zero (s := fullLinks q A i p) (fun _ hy => s.hb.u_eq_zero (mem_sdiff.mp hy).2), zero_add] at hL
  apply hL.trans
  have sub : negPts q A i ⊆ (Y q A \ row A i) \ missedPoints A x := by
    intro z hz
    exact mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun hm => not_neg s hi hx hm hz⟩
  have hsub : missedPoints A x ⊆ Y q A \ row A i := fun _ hz =>
    mem_sdiff.mpr ⟨h hi hx hz, mt mem_row.mp (off_row hx.1 hz)⟩
  have h1 := card_sdiff_add_card_eq_card hsub
  rw [pair_card s hi hx] at h1
  have h2 := card_sdiff_add_card_inter (Y q A) (row A i)
  rw [inter_comm] at h2
  have h3 := card_le_card sub
  unfold S J
  omega

private theorem compare (s : Setup q A δ) (h : BothDef q A)
    (hi : u q A i = 1) (hm : u q A M = 1) (hne : M ≠ i) :
    J q A i + J q A M + 2 + ((row A M ∩ row A i) \ Y q A).card ≤ S q A := by
  obtain ⟨x, hx⟩ := s.ho (i := i) (mem_X.mpr (by omega))
  obtain ⟨z, hz⟩ := s.ho (i := M) (mem_X.mpr (by omega))
  have hc := compare_units s hi hx hm hne hz
  rw [inter_eq_left.mpr (h hi hx), inter_eq_left.mpr (h hm hz),
    pair_card s hi hx, pair_card s hm hz] at hc
  omega

private theorem tight_size (s : Setup q A δ) (h : BothDef q A)
    (hi : u q A i = 1) (hmin : 2 * J q A i + 2 ≤ S q A) :
    S q A = 2 * J q A i + 2 ∧ 3 ≤ J q A i := by
  obtain ⟨x, hx⟩ := s.ho (i := i) (mem_X.mpr (by omega))
  obtain ⟨p, b, hne, hpair⟩ := card_eq_two.mp (pair_card s hi hx)
  have hlo := links_lower s h hi hx hne hpair
  obtain ⟨hlp, hup⟩ := cost_bounds s h hi hx (p := p) (by simp [hpair])
  obtain ⟨hlb, hub⟩ := cost_bounds s h hi hx (p := b) (by simp [hpair])
  have hmul : ((J q A i : ℤ) + 3) * ((S q A : ℤ) - 2 * J q A i - 1) ≤
      2 * ((S q A : ℤ) - J q A i - 2) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (J q A i : ℤ) + 3 ≤ (fullLinks q A i p).card + ((fullLinks q A i b).card : ℤ)
        by omega) (by omega))
    rw [add_mul, two_mul ((S q A : ℤ) - J q A i - 2)]
    exact add_le_add ((mul_le_mul_of_nonneg_left hlp (Int.natCast_nonneg _)).trans hup)
      ((mul_le_mul_of_nonneg_left hlb (Int.natCast_nonneg _)).trans hub)
  have ht : (S q A : ℤ) = 2 * J q A i + 2 := by
    by_contra hn
    have hprod := mul_nonneg (show 0 ≤ (J q A i : ℤ) by omega)
      (show 0 ≤ (S q A : ℤ) - 2 * J q A i - 3 by omega)
    have hl : 2 * (J q A i : ℤ) + 3 ≤ S q A := by omega
    linarith only [hprod, hmul, hl]
  rw [ht] at hmul
  constructor
  · omega
  · have : (3 : ℤ) ≤ J q A i := by linarith only [hmul]
    omega

/-- Apply (24) to any unit line for which h ≥ J. A pair comparison then
forces equality on every unit line, without fixing a minimizer. -/
private theorem sizes (s : Setup q A δ) (h : BothDef q A) (hi : u q A i = 1) :
    S q A = 2 * J q A i + 2 ∧ 3 ≤ J q A i ∧ J q A i ≤ 5 := by
  have hlo : ∀ ⦃M⦄, u q A M = 1 → S q A ≤ 2 * J q A M + 2 := by
    intro M hm
    by_cases hu : 2 * J q A M + 2 ≤ S q A
    · exact (tight_size s h hm hu).1.le
    · omega
  obtain ⟨j, l, m, hj, hl, hm, hjl, hjm, hlm⟩ := two_lt_card_iff.mp (units_lower s)
  have hj' := mem_units.mp hj
  have hl' := mem_units.mp hl
  have hm' := mem_units.mp hm
  have h1 := hlo hj'
  have h2 := hlo hl'
  have h3 := hlo hm'
  have hu : 2 * J q A i + 2 ≤ S q A := by
    by_cases hji : j = i
    · have := compare s h hi hl' (fun e => hjl (hji.trans e.symm))
      omega
    · have := compare s h hi hj' hji
      omega
  obtain ⟨heq, hmin⟩ := tight_size s h hi hu
  have hb := triple_bound s hjl hjm hlm
  exact ⟨heq, hmin, by omega⟩

private theorem cost_one (s : Setup q A δ) (h : BothDef q A)
    (hi : u q A i = 1) (hx : Ordinary q A i x) (hp : p ∈ missedPoints A x) :
    cost q A i p = 1 := by
  have hc := pair_card s hi hx
  have he := card_erase_of_mem hp
  obtain ⟨b, hb⟩ := card_eq_one.mp (show ((missedPoints A x).erase p).card = 1 by omega)
  have hpair : missedPoints A x = {p,b} := by rw [← hb, insert_erase hp]
  have hmem : b ∈ (missedPoints A x).erase p := by simp [hb]
  obtain ⟨hne, hb'⟩ := mem_erase.mp hmem
  have hlo := links_lower s h hi hx hne.symm hpair
  obtain ⟨heq, _, hmax⟩ := sizes s h hi
  obtain ⟨hlp, hup⟩ := cost_bounds s h hi hx hp
  obtain ⟨hlb, hub⟩ := cost_bounds s h hi hx hb'
  by_contra hn
  have hp' := (mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ cost q A i p by omega)
    (Int.natCast_nonneg _)).trans hup
  have hb'' := (mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ cost q A i b by omega)
    (Int.natCast_nonneg _)).trans hub
  omega

private theorem exact_partner (s : Setup q A δ) (h : BothDef q A) (hi : u q A i = 1)
    (hx : Ordinary q A i x) (hp : p ∈ missedPoints A x) :
    δ + 3 = k q ∧ kappa A i p = J q A i + 1 ∧
      E q A i + v q A p + S q A = (δ : ℤ) + J q A i + 1 := by
  have hδ := s.hδ
  have hc := cost_one s h hi hx hp
  have hs := (sizes s h hi).1
  have hk := ((s.ht hi hx).2.1 hp).2.2
  have hv := outside_budget s (off_row hx.1 hp)
  unfold cost at hc
  omega

/-- Given an outside point b, reserve the other partner p first. Equality
in p's budget leaves only one unit for b. -/
private theorem unit_outside (s : Setup q A δ) (h : BothDef q A)
    (hi : u q A i = 1) (hy : b ∈ Y q A) (he : (i,b) ∉ A) : v q A b = 1 := by
  obtain ⟨x, hx⟩ := s.ho (i := i) (mem_X.mpr (by omega))
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < ((missedPoints A x).erase b).card by
    have := card_le_card_sdiff_add_card (s := missedPoints A x) (t := {b})
    rw [card_singleton, sdiff_singleton_eq_erase, pair_card s hi hx] at this
    omega)
  obtain ⟨hne, hpx⟩ := mem_erase.mp hp
  have hb := (exact_partner s h hi hx hpx).2.2
  have hout := off_row hx.1 hpx
  have hd := s.hd.sum_v_add_outside s.hb (insert p (insert b (row A i)))
  rw [sum_insert (fun hh => (mt mem_row.mp hout) ((mem_insert.mp hh).resolve_left hne)),
    sum_insert (mt mem_row.mp he), ← E] at hd
  have heq : Y q A \ insert p (insert b (row A i)) = (Y q A \ row A i) \ {p,b} := by
    ext
    simp only [mem_sdiff, mem_singleton, mem_insert, not_or, and_comm, and_left_comm, and_assoc]
  rw [heq] at hd
  have hc := card_sdiff_add_card_inter (Y q A) (row A i)
  rw [inter_comm] at hc
  have hl := card_le_card_sdiff_add_card (s := Y q A \ row A i) (t := {p,b})
  rw [card_pair hne] at hl
  have hv := mem_Y.mp hy
  unfold S J at hb
  omega

/-- Direct 15 (25), including δ = k − 3 and separation at all full points. -/
public theorem rigidity (s : Setup q A δ) (h : BothDef q A) : Rigid q A δ := by
  refine ⟨?_, fun _ hi => (sizes s h hi).1, fun _ hi => (sizes s h hi).2.1,
    fun _ _ hi hy he => unit_outside s h hi hy he,
    fun _ _ _ hi hx hp => (exact_partner s h hi hx hp).2.1, ?_⟩
  · obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (units q A).card from
      lt_of_lt_of_le (by decide) (units_lower s))
    have hunit := mem_units.mp hi
    obtain ⟨x, hx⟩ := s.ho (i := i) (mem_X.mpr (by omega))
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (missedPoints A x).card by
      rw [pair_card s hunit hx]
      decide)
    exact (exact_partner s h hunit hx hp).1
  · intro i M z hi hm hne hz hz'
    by_contra hn
    have hc := compare s h hi hm hne
    have h1 := (sizes s h hi).1
    have h2 := (sizes s h hm).1
    have hp : 0 < ((row A M ∩ row A i) \ Y q A).card :=
      card_pos.mpr ⟨z, mem_sdiff.mpr ⟨mem_inter.mpr ⟨hz', hz⟩, hn⟩⟩
    omega

end Grid.LargeProof
