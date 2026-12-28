module

public import Grid.Exception.Pencil
public import Grid.Exception.Assemble

/-! Direct 16 I §3.1. Once both supports have size two, the full point
at the intersection determines a third line through both deficient points. -/

public section

namespace Grid.Violation

variable {q : ℕ} {A : Board (n q)} {i N r p z : Fin (n q)}

private theorem pair_support {s : Finset (Fin (n q))} (hs : s.card = 2)
    (hi : i ∈ s) (hn : N ∈ s) (hne : i ≠ N) : s = {i, N} := by
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [hs, Finset.card_pair hne])
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨hi, hn⟩

/-- The pencil at the full intersection consists of i, N and k−2 clean lines.
Their mate must contain both deficient points, by the actual deficit sum. -/
private theorem third_line (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A (k q - 3)) (hX : X q A = {i, N}) (hY : Y q A = {p, z})
    (hr : r ∉ Y q A) (hri : r ∈ row A i) (hrn : r ∈ row A N)
    (hip : p ∈ row A i) (hnz : z ∈ row A N) (hpz : p ≠ z) :
    ∃ T, i ≠ T ∧ N ≠ T ∧ p ∈ row A T ∧ z ∈ row A T ∧
      ∀ w ∈ row A T, w ≠ p → w ≠ z → NoJoin A r w := by
  have hk : 8 ≤ k q := by unfold k; omega
  have hv := v_eq_zero_iff.mp (hb.v_eq_zero hr)
  have hsub : X q A ⊆ col A r := by
    rw [hX, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem_col.mpr (mem_row.mp hri), mem_col.mpr (mem_row.mp hrn)⟩
  have hF : F q A r = ((k q - 3 : ℕ) : ℤ) := by
    rw [← hd.sum_X hb]
    exact (Finset.sum_subset hsub fun _ _ h => hb.u_eq_zero h).symm
  have hP : (missedPoints A r).card = k q - 2 := by
    have h := Noncollinear hf hv
    rw [hF] at h
    omega
  have hdis : Disjoint (missedPoints A r) (Y q A) := by
    apply Finset.disjoint_left.mpr
    intro w hw hy
    rw [hY, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_missedPoints hri) hip hw
    · exact Finset.disjoint_left.mp (disjoint_missedPoints hrn) hnz hw
  have hc : col A r \ X q A ⊆ col A r ∩ cleanLines q A := by
    intro l hl
    obtain ⟨hlr, hlx⟩ := Finset.mem_sdiff.mp hl
    refine Finset.mem_inter.mpr ⟨hlr, mem_cleanLines.mpr
      ⟨u_eq_zero_iff.mp (hb.u_eq_zero hlx), J_eq_zero_iff.mpr ?_⟩⟩
    apply Finset.disjoint_left.mpr
    intro w hw hy
    have hrw : r ≠ w := fun h => hr (h ▸ hy)
    rw [hY, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [hX, Finset.mem_insert, Finset.mem_singleton] at hlx
    rcases hy with rfl | rfl
    · exact hlx (.inl (hf.row_eq hrw (mem_col.mp hlr) (mem_row.mp hw)
        (mem_row.mp hri) (mem_row.mp hip)))
    · exact hlx (.inr (hf.row_eq hrw (mem_col.mp hlr) (mem_row.mp hw)
        (mem_row.mp hrn) (mem_row.mp hnz)))
  have hK : k q - 2 ≤ K q A r := by
    have h := Finset.card_le_card hc
    rw [Finset.card_sdiff_of_subset hsub] at h
    have hX2 : (X q A).card ≤ 2 := by
      rw [hX]
      exact (Finset.card_insert_le _ _).trans (by simp)
    unfold colDeg at hv
    unfold K
    omega
  have hm : 2 ≤ (missedPoints A r \ Y q A).card := by
    rw [Finset.sdiff_eq_self_of_disjoint hdis, hP]
    omega
  obtain ⟨T, hrt, ha, ht⟩ := mate hf hb (by omega : 0 < K q A r) hm
  have hit : i ≠ T := fun h => hrt (h ▸ hri)
  have hnt : N ≠ T := fun h => hrt (h ▸ hrn)
  have hfull := u_eq_zero_iff.mp (hb.u_eq_zero (i := T) (by simp [hX, hit.symm, hnt.symm]))
  have hsubT : Y q A ⊆ row A T := by
    have hle : K q A r ≤ (avoidLines A T).card := Finset.card_le_card ha
    have he := Avoidance hf hfull
    intro x hx
    by_contra hnx
    have := hd.E_add_v_le hb (mt mem_row.mpr hnx)
    have := mem_Y.mp hx
    omega
  refine ⟨T, hit, hnt, hsubT (by simp [hY]), hsubT (by simp [hY]), ?_⟩
  rw [Finset.sdiff_eq_self_of_disjoint hdis] at ht
  have heq : missedPoints A r = row A T \ Y q A := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun _ hw => Finset.mem_sdiff.mpr ⟨ht hw, Finset.disjoint_left.mp hdis hw⟩
    · unfold rowDeg at hfull
      rw [Finset.card_sdiff_of_subset hsubT, hfull, hP, hY, Finset.card_pair hpz]
  intro w hw hwp hwz
  apply mem_missedPoints.mp
  rw [heq]
  exact Finset.mem_sdiff.mpr ⟨hw, by simp [hY, hwp, hwz]⟩

/-- The exceptional pair of supports gives a split with the chosen row as i. -/
theorem double (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A (k q - 3)) (hi : i ∈ X q A) (hn : N ∈ X q A) (hne : i ≠ N)
    (hR : R q A = 2) (hS : S q A = 2) (ht : u q A i + u q A N = ((k q : ℤ) - 3))
    (hj : J q A i = 1) (hjn : J q A N = 1) (he : eta q A i N = 1)
    (hm : ∀ x, Ordinary q A i x → missedPoints A x \ Y q A = fullRow q A N \ fullRow q A i) :
    ∃ s : SplitData q A, s.i = i := by
  have hX := pair_support hR hi hn hne
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp he
  obtain ⟨hri', hrn'⟩ := Finset.mem_inter.mp (hr.symm ▸ Finset.mem_singleton_self r :
    r ∈ fullRow q A i ∩ fullRow q A N)
  obtain ⟨hri, hrY⟩ := Finset.mem_sdiff.mp hri'
  have hrn := (Finset.mem_sdiff.mp hrn').1
  have hcross : ∀ w ∈ row A i, w ∈ row A N → w = r := fun _ hw hw' =>
    hf.col_eq hne (mem_row.mp hw) (mem_row.mp hw') (mem_row.mp hri) (mem_row.mp hrn)
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hj
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hjn
  obtain ⟨hip, hpY⟩ := Finset.mem_inter.mp (hp.symm ▸ Finset.mem_singleton_self p :
    p ∈ row A i ∩ Y q A)
  obtain ⟨hnz, hzY⟩ := Finset.mem_inter.mp (hz.symm ▸ Finset.mem_singleton_self z :
    z ∈ row A N ∩ Y q A)
  have hrp : r ≠ p := fun h => hrY (h ▸ hpY)
  have hrz : r ≠ z := fun h => hrY (h ▸ hzY)
  have hpz : p ≠ z := fun h => hrp (hcross p hip (h ▸ hnz)).symm
  have hY := pair_support hS hpY hzY hpz
  obtain ⟨T, hit, hnt, htp, htz, hmiss⟩ :=
    third_line hq hf hb hd hX hY hrY hri hrn hip hnz hpz
  have hut := mem_X.mp hi
  have huh := mem_X.mp hn
  refine assemble (t := (u q A i).toNat) (h := (u q A N).toNat) hq hf hb hd (by omega)
    (by omega) ⟨hne, hit, hnt⟩ ⟨hrp, hrz, hpz⟩ ⟨hri, hip⟩ ⟨hrn, hnz⟩ ⟨htp, htz⟩
    (by omega) (by omega) ?_ ?_ ?_ hmiss
  · exact fun l hli hln => hb.u_eq_zero (by simp [hX, hli, hln])
  · exact fun x hxp hxz => hb.v_eq_zero (by simp [hY, hxp, hxz])
  intro x hx hxr hxp y hy hyr hyz
  have hxo : Ordinary q A i x := by
    refine ⟨hx, hb.v_eq_zero (fun hxy => hxp ?_), ?_⟩
    · rw [← Finset.mem_singleton, ← hp]
      exact Finset.mem_inter.mpr ⟨hx, hxy⟩
    intro l hl hli hxl
    have hln : l = N := by simpa [hX, hli] using hl
    exact hxr (hcross x hx (hln ▸ hxl))
  have hyf : y ∈ fullRow q A N := by
    refine Finset.mem_sdiff.mpr ⟨hy, fun hyy => hyz ?_⟩
    rw [← Finset.mem_singleton, ← hz]
    exact Finset.mem_inter.mpr ⟨hy, hyy⟩
  have hym : y ∈ missedPoints A x \ Y q A := by
    rw [hm x hxo]
    exact Finset.mem_sdiff.mpr ⟨hyf, fun h => hyr (hcross y (Finset.mem_sdiff.mp h).1 hy)⟩
  exact mem_missedPoints.mp (Finset.mem_sdiff.mp hym).1

end Grid.Violation
