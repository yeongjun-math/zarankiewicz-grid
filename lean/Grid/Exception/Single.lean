module

public import Grid.Exception.Pencil
public import Grid.Exception.Assemble

/-! Direct 16 I §3.2. The three full points on the sole deficient row. -/

public section

namespace Grid.Violation

/-- Choose the three images in cyclic order. The image of p cannot be r,
so it is a. This rules out a two-cycle between a and r. -/
private theorem three_cycle {α : Type} [DecidableEq α] {s : Finset α} {f : α → α → Prop}
    (hc : s.card = 3) (step : ∀ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x y)
    (inj : ∀ x ∈ s, ∀ y ∈ s, ∀ w ∈ s, f x w → f y w → x = y) :
    ∃ a r p, a ≠ r ∧ a ≠ p ∧ r ≠ p ∧ s = {a, r, p} ∧ f a r ∧ f r p ∧ f p a := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨r, hr, har, far⟩ := step a ha
  obtain ⟨p, hp, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a, r} : Finset α).card < s.card by simp [har, hc])
  have hap : a ≠ p := fun h => hnot (Finset.mem_insert.mpr (Or.inl h.symm))
  have hrp : r ≠ p := fun h => hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm))
  have he : s = {a, r, p} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hr
      · exact hp
    · simp [hc, har, hap, hrp]
  obtain ⟨x, hx, hpx, fpx⟩ := step p hp
  have hxr : x ≠ r := by
    intro h
    exact hap (inj a ha p hp r hr far (h ▸ fpx))
  have hxa : x = a := by simpa [he, hxr, hpx.symm] using hx
  subst x
  obtain ⟨y, hy, hry, fry⟩ := step r hr
  have hya : y ≠ a := by
    intro h
    exact hrp (inj r hr p hp a ha (h ▸ fry) fpx)
  have hyp : y = p := by simpa [he, hya, hry.symm] using hy
  subst y
  exact ⟨a, r, p, har, hap, hrp, he, far, fry, fpx⟩

variable {q : ℕ} {A : Board (n q)} {i : Fin (n q)}

/-- When R = S = 1, take N and T from two consecutive steps of the cycle.
Only the chosen row i is deficient, so N and the point p have deficit zero. -/
theorem single (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A (k q - 3)) (hi : i ∈ X q A) (hR : R q A = 1) (hS : S q A = 1)
    (ht : u q A i = ((k q : ℤ) - 3)) (hJ : J q A i = 0)
    (hm : ∀ x ∈ row A i, ∃ N, x ∉ row A N ∧ Avoids q A x N ∧ J q A N = 1 ∧
      eta q A i N = 1 ∧ missedPoints A x \ Y q A = fullRow q A N \ fullRow q A i) :
    ∃ s : SplitData q A, s.i = i := by
  have hk : 8 ≤ k q := by unfold k; omega
  have hc : (row A i).card = 3 := by unfold u rowDeg at ht; omega
  have hfull : ∀ l, l ≠ i → u q A l = 0 := by
    intro l hli
    exact hb.u_eq_zero fun hl => hli (Finset.card_le_one_iff.mp hR.le hl hi)
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hS
  have hzout : z ∉ row A i := fun h =>
    Finset.disjoint_left.mp (J_eq_zero_iff.mp hJ) h (by rw [hz]; exact Finset.mem_singleton_self _)
  have lower : ∀ x ∈ row A i, k q ≤ K q A x + 2 := by
    intro x hx
    have hv := hb.v_eq_zero (Finset.disjoint_left.mp (J_eq_zero_iff.mp hJ) hx)
    have := hf.clean_through_lower hb hi hx hv
    have ha : a q A x ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans hR.le
    unfold K
    omega
  let f := fun x y => ∃ N, x ∉ row A N ∧ Avoids q A x N ∧ y ∈ row A N ∧ z ∈ row A N ∧
    ∀ w ∈ row A N, w ≠ y → w ≠ z → NoJoin A x w
  have step : ∀ x ∈ row A i, ∃ y ∈ row A i, x ≠ y ∧ f x y := by
    intro x hx
    obtain ⟨N, hxN, ha, hJN, he, hmN⟩ := hm x hx
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (fullRow q A i ∩ fullRow q A N).card from
      Nat.zero_lt_one.trans_eq he.symm)
    obtain ⟨hyi, hyN⟩ := Finset.mem_inter.mp hy
    have hyi' := (Finset.mem_sdiff.mp hyi).1
    have hyN' := (Finset.mem_sdiff.mp hyN).1
    have hzN : z ∈ row A N := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (row A N ∩ Y q A).card from
        Nat.zero_lt_one.trans_eq hJN.symm)
      rw [hz, Finset.mem_inter, Finset.mem_singleton] at hw
      exact hw.2 ▸ hw.1
    refine ⟨y, hyi', fun h => hxN (h.symm ▸ hyN'), N, hxN, ha, hyN', hzN, ?_⟩
    intro w hw hwy hwz
    have hiN : i ≠ N := fun h => hxN (h ▸ hx)
    have hwi : w ∉ row A i := fun hw' =>
      hwy (hf.col_eq hiN (mem_row.mp hw') (mem_row.mp hw) (mem_row.mp hyi') (mem_row.mp hyN'))
    have hmiss : w ∈ missedPoints A x \ Y q A := by
      rw [hmN]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hw, by simpa [hz] using hwz⟩,
        fun h => hwi (Finset.mem_sdiff.mp h).1⟩
    exact mem_missedPoints.mp (Finset.mem_sdiff.mp hmiss).1
  have inj : ∀ x ∈ row A i, ∀ y ∈ row A i, ∀ w ∈ row A i, f x w → f y w → x = y := by
    rintro x hx y hy w hw ⟨N, hxN, ha, hwN, hzN, _⟩ ⟨T, _, hb', hwT, hzT, _⟩
    have hwz : w ≠ z := fun h => hzout (h ▸ hw)
    have he := hf.row_eq hwz (mem_row.mp hwN) (mem_row.mp hzN) (mem_row.mp hwT) (mem_row.mp hzT)
    subst T
    by_contra hxy
    have hNi : N ≠ i := fun h => hxN (h.symm ▸ hx)
    have := two_pencils hf hb hd hi hx hy hxy ha hb' (hfull N hNi)
    have := lower x hx
    have := lower y hy
    omega
  obtain ⟨a, r, p, _, _, hrp, he, ⟨N, haN, _, hrN, hzN, hAC⟩,
    ⟨T, hrT, _, hpT, hzT, hrZ⟩, _⟩ := three_cycle hc step inj
  have hai : a ∈ row A i := by simp [he]
  have hri : r ∈ row A i := by simp [he]
  have hpi : p ∈ row A i := by simp [he]
  have hiN : i ≠ N := fun h => haN (h ▸ hai)
  have hiT : i ≠ T := fun h => hrT (h ▸ hri)
  have hNT : N ≠ T := fun h => hrT (h ▸ hrN)
  have hrz : r ≠ z := fun h => hzout (h ▸ hri)
  have hpz : p ≠ z := fun h => hzout (h ▸ hpi)
  refine assemble (t := k q - 3) (h := 0) hq hf hb hd (by omega) rfl ⟨hiN, hiT, hNT⟩
    ⟨hrp, hrz, hpz⟩ ⟨hri, hpi⟩ ⟨hrN, hzN⟩ ⟨hpT, hzT⟩ (by omega)
    (by simpa using hfull N hiN.symm) (fun l hli _ => hfull l hli) ?_ ?_ hrZ
  · intro x _ hxz
    exact hb.v_eq_zero (by simpa [hz] using hxz)
  · intro x hx hxr hxp
    have hxa : x = a := by simpa [he, hxr, hxp] using hx
    exact hxa.symm ▸ hAC

end Grid.Violation
