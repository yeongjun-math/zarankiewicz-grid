module

public import Grid.Local.Intersection

/-! The common last step of direct 16 I §§3.1–3.2. -/

public section

namespace Grid.Violation

variable {q t h : ℕ} {A : Board (n q)} {i N T r p z : Fin (n q)}

private theorem tail_mem {s : Finset (Fin (n q))} {x : Fin (n q)} :
    x ∈ s \ {r, p} ↔ x ∈ s ∧ x ≠ r ∧ x ≠ p := by
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]

private theorem tail_size {s : Finset (Fin (n q))} (h : r ∈ s ∧ p ∈ s) (hne : r ≠ p) :
    (s \ {r, p}).card + 2 = s.card ∧ s = {r, p} ∪ (s \ {r, p}) := by
  have hs : ({r, p} : Finset _) ⊆ s := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using h
  have hc := Finset.card_sdiff_add_card_eq_card hs
  rw [Finset.card_pair_eq_two_iff.mpr hne] at hc
  exact ⟨hc, (Finset.union_sdiff_of_subset hs).symm⟩

private theorem outside (hf : Free A) (hiN : i ≠ N)
    (hir : r ∈ row A i) (hnr : r ∈ row A N) {x : Fin (n q)}
    (hxi : x ∈ row A i) (hxr : x ≠ r) : x ∉ row A N :=
  fun hxn => hxr (hf.col_eq hiN (mem_row.mp hxi) (mem_row.mp hxn)
    (mem_row.mp hir) (mem_row.mp hnr))

/-- The missed points of every y on the opposite side are exhausted by
the first side. Thus p sees the whole opposite line N. The deficit difference
counts exactly the lines through p that avoid N. -/
private theorem connector (hf : Free A) (hb : Bounded (k q) A)
    (hiN : i ≠ N) (hnT : N ≠ T) (hrp : r ≠ p) (hpz : p ≠ z)
    (hi : r ∈ row A i ∧ p ∈ row A i) (hn : r ∈ row A N ∧ z ∈ row A N)
    (ht : p ∈ row A T ∧ z ∈ row A T)
    (hu : ∀ l, l ≠ i → l ≠ N → u q A l = 0)
    (hv : ∀ x, x ≠ p → x ≠ z → v q A x = 0)
    (hsize : ((row A i \ {r, p}).card : ℤ) = 1 + u q A N)
    (hap : ∀ x ∈ row A i \ {r, p}, ∀ y ∈ row A N \ {r, z}, NoJoin A x y) :
    v q A p ≤ u q A N ∧
      (v q A p = u q A N → Connects A p i T (row A N \ {r, z})) := by
  have hpn := outside hf hiN hi.1 hn.1 hi.2 hrp.symm
  have hj : ∀ y ∈ row A N \ {r, z}, ∃ l, l ≠ i ∧ l ≠ T ∧ (l, p) ∈ A ∧ (l, y) ∈ A := by
    intro y hy
    obtain ⟨hyn, hyr, hyz⟩ := tail_mem.mp hy
    have hyp : y ≠ p := fun he => hpn (he ▸ hyn)
    have hyi := outside hf hiN.symm hn.1 hi.1 hyn hyr
    have hyt := outside hf hnT hn.2 ht.2 hyn hyz
    have ho : Ordinary q A N y := by
      refine ⟨hyn, hv y hyp hyz, ?_⟩
      intro l hl hlN
      by_cases hli : l = i
      · exact hli.symm ▸ hyi
      · exact False.elim ((mem_X.mp hl).ne (hu l hli hlN).symm)
    have hm : row A i \ {r, p} = missedPoints A y := by
      refine Finset.eq_of_subset_of_card_le
        (fun x hx => mem_missedPoints.mpr (hap x hx y hy).symm) ?_
      have := ho.card_missedPoints hf hb
      omega
    by_contra hno
    have hp : p ∈ missedPoints A y := by
      refine mem_missedPoints.mpr ⟨hyp, fun l hly hlp => ?_⟩
      exact hno ⟨l, fun he => hyi (he ▸ mem_row.mpr hly),
        fun he => hyt (he ▸ mem_row.mpr hly), hlp, hly⟩
    rw [← hm] at hp
    exact (tail_mem.mp hp).2.2 rfl
  have hmiss : row A N ∩ missedPoints A p = ∅ := by
    apply Finset.disjoint_iff_inter_eq_empty.mp
    refine Finset.disjoint_left.mpr fun y hyn hmy => ?_
    have hm := (mem_missedPoints.mp hmy).2
    by_cases hyr : y = r
    · exact hm i (mem_row.mp hi.2) (hyr.symm ▸ mem_row.mp hi.1)
    by_cases hyz : y = z
    · exact hm T (mem_row.mp ht.1) (hyz.symm ▸ mem_row.mp ht.2)
    obtain ⟨l, _, _, hlp, hly⟩ := hj y (tail_mem.mpr ⟨hyn, hyr, hyz⟩)
    exact hm l hlp hly
  have hc := hf.avoid_through (q := q) (mt mem_row.mpr hpn)
  rw [hmiss, Finset.card_empty] at hc
  refine ⟨by omega, fun he => ⟨?_, hj⟩⟩
  intro l hlp hli hlT
  have hnone : (col A p ∩ avoidLines A N).card = 0 := by omega
  have hmeet : ¬Disjoint (row A N) (row A l) := by
    intro hdis
    have hNl : N ≠ l := fun h => hpn (h.symm ▸ mem_row.mpr hlp)
    have hl : l ∈ col A p ∩ avoidLines A N :=
      Finset.mem_inter.mpr ⟨mem_col.mpr hlp, mem_avoidLines.mpr ⟨hNl, hdis⟩⟩
    exact (Finset.card_pos.mpr ⟨l, hl⟩).ne hnone.symm
  obtain ⟨y, hyn, hyl⟩ := Finset.not_disjoint_iff.mp hmeet
  have hyr : y ≠ r := fun he => hli (hf.row_eq hrp (he ▸ mem_row.mp hyl) hlp
    (mem_row.mp hi.1) (mem_row.mp hi.2))
  have hyz : y ≠ z := fun he => hlT (hf.row_eq hpz hlp (he ▸ mem_row.mp hyl)
    (mem_row.mp ht.1) (mem_row.mp ht.2))
  exact ⟨y, tail_mem.mpr ⟨hyn, hyr, hyz⟩, mem_row.mp hyl⟩

/-- Both branches retain the chosen row i. The case h = 0 needs no
positivity hypothesis on the second line or its opposite point. -/
theorem assemble (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A (k q - 3)) (ht : 0 < t) (hs : t + h = k q - 3)
    (hl : i ≠ N ∧ i ≠ T ∧ N ≠ T) (hp : r ≠ p ∧ r ≠ z ∧ p ≠ z)
    (hi : r ∈ row A i ∧ p ∈ row A i) (hn : r ∈ row A N ∧ z ∈ row A N)
    (ht' : p ∈ row A T ∧ z ∈ row A T)
    (hui : u q A i = (t : ℤ)) (hun : u q A N = (h : ℤ))
    (hu : ∀ l, l ≠ i → l ≠ N → u q A l = 0)
    (hv : ∀ x, x ≠ p → x ≠ z → v q A x = 0)
    (hac : ∀ x ∈ row A i, x ≠ r → x ≠ p →
      ∀ y ∈ row A N, y ≠ r → y ≠ z → NoJoin A x y)
    (hrz : ∀ w ∈ row A T, w ≠ p → w ≠ z → NoJoin A r w) :
    ∃ s : SplitData q A, s.i = i := by
  let B := row A i \ {r, p}
  let C := row A N \ {r, z}
  let Z := row A T \ {p, z}
  obtain ⟨bi, ei⟩ := tail_size hi hp.1
  obtain ⟨cn, en⟩ := tail_size hn hp.2.1
  obtain ⟨zt, et⟩ := tail_size ht' hp.2.2
  have hk : 8 ≤ k q := by unfold k; omega
  have sb : B.card = h + 1 := by
    unfold B
    unfold u rowDeg at hui
    omega
  have sc : C.card = t + 1 := by
    unfold C
    unfold u rowDeg at hun
    omega
  have sz : Z.card = k q - 2 := by
    have htdeg : (row A T).card = k q :=
      u_eq_zero_iff.mp (hu T hl.2.1.symm hl.2.2.symm)
    unfold Z
    omega
  have hbc : ∀ x ∈ B, ∀ y ∈ C, NoJoin A x y := by
    intro x hx y hy
    obtain ⟨hxi, hxr, hxp⟩ := tail_mem.mp hx
    obtain ⟨hyn, hyr, hyz⟩ := tail_mem.mp hy
    exact hac x hxi hxr hxp y hyn hyr hyz
  have hw : ∀ w ∈ Z, NoJoin A r w := by
    intro w hw
    obtain ⟨hwt, hwp, hwz⟩ := tail_mem.mp hw
    exact hrz w hwt hwp hwz
  have hbn : ∀ x ∈ B, x ∉ row A N := fun _ hx =>
    outside hf hl.1 hi.1 hn.1 (tail_mem.mp hx).1 (tail_mem.mp hx).2.1
  have hci : ∀ x ∈ C, x ∉ row A i := fun _ hx =>
    outside hf hl.1.symm hn.1 hi.1 (tail_mem.mp hx).1 (tail_mem.mp hx).2.1
  have hbt : ∀ x ∈ B, x ∉ row A T := fun _ hx =>
    outside hf hl.2.1 hi.2 ht'.1 (tail_mem.mp hx).1 (tail_mem.mp hx).2.2
  have hct : ∀ x ∈ C, x ∉ row A T := fun _ hx =>
    outside hf hl.2.2 hn.2 ht'.2 (tail_mem.mp hx).1 (tail_mem.mp hx).2.2
  have hsep : Disjoint ({r, p, z} : Finset _) (B ∪ C ∪ Z) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_union] at hx'
    rcases hx' with (hb' | hc') | hz'
    · obtain ⟨_, hxr, hxp⟩ := tail_mem.mp hb'
      exact hbn x hb' ((hx.resolve_left hxr |>.resolve_left hxp).symm ▸ hn.2)
    · obtain ⟨_, hxr, hxz⟩ := tail_mem.mp hc'
      exact hci x hc' ((hx.resolve_left hxr |>.resolve_right hxz).symm ▸ hi.2)
    · obtain ⟨_, hxp, hxz⟩ := tail_mem.mp hz'
      exact (hw x hz').1 (hx.resolve_right (not_or.mpr ⟨hxp, hxz⟩)).symm
  have hparts : Disjoint B C ∧ Disjoint B Z ∧ Disjoint C Z :=
    ⟨Finset.disjoint_left.mpr fun x hx hy => hbn x hx (tail_mem.mp hy).1,
     Finset.disjoint_left.mpr fun x hx hy => hbt x hx (tail_mem.mp hy).1,
     Finset.disjoint_left.mpr fun x hx hy => hct x hx (tail_mem.mp hy).1⟩
  have hbp : (B.card : ℤ) = 1 + u q A N := by omega
  have hcz : (C.card : ℤ) = 1 + u q A i := by omega
  obtain ⟨hple, hpc⟩ := connector hf hb hl.1 hl.2.2 hp.1 hp.2.2 hi hn ht' hu hv hbp hbc
  obtain ⟨hzle, hzc⟩ := connector hf hb hl.1.symm hl.2.1 hp.2.1 hp.2.2.symm hn hi ht'.symm
    (fun l hN hi => hu l hi hN) (fun x hz hp => hv x hp hz) hcz
    (fun y hy x hx => (hbc x hx y hy).symm)
  have hsum : ∑ x ∈ ({p, z} : Finset _), v q A x = ((k q - 3 : ℕ) : ℤ) := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans hd.sum_v
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hv x hx.1 hx.2
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hp.2.2),
    Finset.sum_singleton] at hsum
  have vp : v q A p = (h : ℤ) := by omega
  have vz : v q A z = (t : ℤ) := by omega
  exact ⟨⟨t, h, ht, hs, i, N, T, r, p, z, B, C, Z, hl, hp, hsep, hparts,
    ei, en, et, sb, sc, sz, hui, hun, hu, vp, vz, hv, hbc, hw,
    hpc (vp.trans hun.symm), hzc (vz.trans hui.symm)⟩, rfl⟩

end Grid.Violation
