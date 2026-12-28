module

public import Grid.Large.Pencil

/-! Direct 15 §4.3. Full avoiding lines missed by the first partner. -/

namespace Grid.LargeProof

open Finset

variable {q δ : ℕ} {A : Board (n q)} {i p : Fin (n q)}

private theorem full_sub : col A p ∩ fullAvoidLines q A i ⊆ col A p ∩ avoidLines A i :=
  inter_subset_inter (Finset.Subset.refl _) (filter_subset _ _)

private theorem rho_rows (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hi : u q A i = 1) (he : (i,p) ∉ A)
    {D : Finset (Fin (n q))} (hni : i ∉ D)
    (hdp : Disjoint D (col A p)) (hda : Disjoint D (avoidLines A i)) :
    1 + (∑ y ∈ D, u q A y) + (∑ y ∈ links A i p, u q A y) +
      (∑ y ∈ avoidLines A i ∩ X q A, u q A y) ≤ δ := by
  let W := avoidLines A i ∩ X q A
  have h₁ : Disjoint D (links A i p) :=
    disjoint_left.mpr fun _ hy hl => disjoint_left.mp hdp hy (mem_sdiff.mp hl).1
  have h₂ : Disjoint (D ∪ links A i p) W := by
    refine disjoint_left.mpr fun y hy hw => ?_
    have ha := (mem_inter.mp hw).1
    rcases mem_union.mp hy with hd' | hl
    · exact disjoint_left.mp hda hd' ha
    · exact (mem_sdiff.mp hl).2 ha
  have h₃ : i ∉ (D ∪ links A i p) ∪ W := by
    intro h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact hni h
      · exact he (mem_col.mp (mem_sdiff.mp h).1)
    · exact (mem_avoidLines.mp (mem_inter.mp h).1).1 rfl
  have h := hd.sum_u_add_outside hb (insert i ((D ∪ links A i p) ∪ W))
  rw [sum_insert h₃, hi, sum_union h₂, sum_union h₁] at h
  unfold W at h
  omega

/-- A deficient avoiding line gives an extra unit. Either its own deficit exceeds
one, or it has a deficient point. This point is p or is outside the negative terms. -/
private theorem rho_reserve (hpos : ∀ ⦃i⦄, u q A i = 1 → 0 < J q A i)
    (hp : p ∉ negPts q A i) :
    (if (avoidLines A i ∩ X q A).card = 0 then 1 else 2 : ℤ) +
      (avoidLines A i ∩ X q A).card + (negPts q A i).card + r q A i p ≤
      1 + (∑ y ∈ avoidLines A i ∩ X q A, u q A y) +
        (Y q A \ insert p (row A i)).card + (col A p ∩ avoidLines A i).card := by
  let W := avoidLines A i ∩ X q A
  have hcost : ∀ y ∈ W, (1 : ℤ) ≤ u q A y := by
    intro y hy
    have := mem_X.mp (mem_inter.mp hy).2
    omega
  have hw := sum_le_sum hcost
  rw [sum_const, nsmul_eq_mul, mul_one] at hw
  have hn : negPts q A i ⊆ Y q A \ insert p (row A i) := by
    intro z hz
    obtain ⟨hy, hne⟩ := mem_sdiff.mp (mem_filter.mp hz).1
    refine mem_sdiff.mpr ⟨hy, fun h => ?_⟩
    rcases mem_insert.mp h with rfl | h
    · exact hp hz
    · exact hne h
  have hc := full_sub (A := A) (i := i) (p := p)
  have hn' := card_le_card hn
  have hc' := card_le_card hc
  unfold W at hw
  unfold r
  split
  · omega
  next h =>
    obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨ha, hx⟩ := mem_inter.mp hy
    by_cases hu : u q A y = 1
    · obtain ⟨z, hz⟩ := card_pos.mp (hpos hu)
      obtain ⟨hzr, hzy⟩ := mem_inter.mp hz
      by_cases hzp : z = p
      · subst z
        have hcy : y ∈ col A p ∩ avoidLines A i :=
          mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hzr), ha⟩
        have hlt := card_lt_card (show col A p ∩ fullAvoidLines q A i ⊂
            col A p ∩ avoidLines A i from ⟨hc, fun hsub => by
          have hh := (mem_fullAvoidLines.mp (mem_inter.mp (hsub hcy)).2).2
          exact (mem_X.mp hx).ne (u_eq_zero_iff.mpr hh).symm⟩)
        omega
      · have hzn : z ∈ Y q A \ insert p (row A i) := by
          refine mem_sdiff.mpr ⟨hzy, fun h => ?_⟩
          exact disjoint_left.mp (mem_avoidLines.mp ha).2
            ((mem_insert.mp h).resolve_left hzp) hzr
        have hlt := card_lt_card (show negPts q A i ⊂ Y q A \ insert p (row A i) from
          ⟨hn, fun hsub => by
            have he := (mem_filter.mp (hsub hzn)).2
            have hg : 0 < (col A z ∩ avoidLines A i).card :=
              card_pos.mpr ⟨y, mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hzr), ha⟩⟩
            exact hg.ne' he⟩)
        omega
    · have hlt := sum_lt_sum hcost ⟨y, hy, lt_of_le_of_ne (hcost y hy) (Ne.symm hu)⟩
      rw [sum_const, nsmul_eq_mul, mul_one] at hlt
      unfold W at hlt
      omega

/-- Direct 15 (14+), applied to any collection D of other lines meeting i and
missing p. The sum on D is charged to the full avoiding lines not through p. -/
public theorem rho_bound (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q)
    (hpos : ∀ ⦃i⦄, u q A i = 1 → 0 < J q A i)
    (hi : u q A i = 1) (he : (i,p) ∉ A) (hj : 2 ≤ kappa A i p) (hr : 3 ≤ r q A i p)
    {D : Finset (Fin (n q))} (hni : i ∉ D)
    (hdp : Disjoint D (col A p)) (hda : Disjoint D (avoidLines A i)) :
    (∑ y ∈ D, u q A y) + (r q A i p : ℤ) +
      (if (avoidLines A i ∩ X q A).card = 0 then 1 else 2 : ℤ) ≤
        (fullAvoidLines q A i).card := by
  have hm := hf.card_fullAvoidLines hb i
  rw [hi, mul_one] at hm
  have hrow := rho_rows hb hd hi he hni hdp hda
  have hcol := hd.sum_v_add_outside hb (insert p (row A i))
  rw [sum_insert (mt mem_row.mp he), ← E] at hcol
  have hc := hf.kappa_add_card_avoid he
  have hv : v q A p = (k q : ℤ) - colDeg A p := rfl
  have hr' : r q A i p ≤ (col A p ∩ avoidLines A i).card :=
    card_le_card (full_sub (A := A) (i := i) (p := p))
  let x := (k q : ℤ) - 2 - v q A p - kappa A i p - E q A i
  by_cases hx : 1 ≤ x
  · have hp : p ∉ negPts q A i := fun h => by
      have hz : (col A p ∩ avoidLines A i).card = 0 := (mem_filter.mp h).2
      omega
    have hres := rho_reserve hpos hp
    have hv1 := v1_sum hf hb hi he hp (Finset.Subset.refl (links A i p))
    rw [card_links hf he] at hv1
    -- Drop the nonnegative term (j - 2)(x - 1) in (14).
    have hx' : (kappa A i p : ℤ) + 2 * x - 2 ≤ (kappa A i p : ℤ) * x := by
      have hj' : (2 : ℤ) ≤ kappa A i p := by omega
      linarith only [mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hx)]
    unfold x at hx'
    omega
  · have hw' : ((avoidLines A i ∩ X q A).card : ℤ) ≤
        ∑ y ∈ avoidLines A i ∩ X q A, u q A y := by
      simpa only [inter_assoc, inter_self] using hb.card_inter_X_le (avoidLines A i ∩ X q A)
    have hl : 0 ≤ ∑ y ∈ links A i p, u q A y :=
      sum_nonneg fun y _ => hb.u_nonneg y
    unfold x at hx
    split <;> omega

end Grid.LargeProof
