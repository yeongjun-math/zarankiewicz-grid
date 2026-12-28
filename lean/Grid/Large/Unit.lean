module

public import Grid.Large.Basic
public import Grid.Large.UnitObservation

/-! Direct 15 §2. Exclusion of a unique path when either endpoint has deficit one. -/

namespace Grid.LargeProof

open Finset

variable {q δ : ℕ} {A : Board (n q)} {i p y z h : Fin (n q)}

private theorem swap_unit (hu : UnitBoth q A) : UnitBoth q (transpose A) := by
  intro p i he hk z y hp
  rw [kappa_transpose] at hk
  have hu' := hu i p (mt mem_transpose.mpr he) hk y z (path_transpose_iff.mp hp)
  rw [u_transpose, u_transpose, v_transpose, v_transpose]
  exact hu'.symm

private def spokes (A : Board (n q)) (i y z : Fin (n q)) :=
  ((col A z).erase y).erase i

private theorem spoke_mem (hh : h ∈ spokes A i y z) : h ≠ i ∧ h ≠ y ∧ (h,z) ∈ A := by
  simpa only [spokes, mem_erase, mem_col] using hh

private theorem spoke_blank (hf : Free A) (hp : Path A i p y z) (hh : h ∈ spokes A i y z) :
    (h,p) ∉ A := by
  obtain ⟨_, hn, hz⟩ := spoke_mem hh
  exact fun hhp => hn (hf.row_eq hp.2.2.1 hz hhp hp.2.2.2.2.1 hp.2.2.2.2.2)

private theorem spoke_count (hp : Path A i p y z) (hv : v q A z = 0) :
    (spokes A i y z).card = k q - 2 := by
  obtain ⟨_, hy, _, hi, hz, _⟩ := hp
  have hc : (col A z).card = k q := v_eq_zero_iff.mp hv
  rw [spokes, card_erase_of_mem (mem_erase.mpr ⟨hy.symm, mem_col.mpr hi⟩),
    card_erase_of_mem (mem_col.mpr hz), hc, Nat.sub_sub]

/-- Equality in the two pencil counts leaves no deficit outside the pencils and
no unused line through p for any spoke. -/
private theorem pencil_equality (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hp : Path A i p y z)
    (hk : kappa A i p = 1) (hv : v q A p = 1) (hz : v q A z = 0) :
    (∀ j ∈ X q A, (j,p) ∈ A ∨ (j,z) ∈ A) ∧
    (∀ h ∈ spokes A i y z, ∀ j ∈ col A p, j ∉ avoidLines A h) := by
  have hsum := pencil_sum_le hf hp hz
  obtain ⟨he, hy, hzp, hiz, hyz, hyp⟩ := hp
  let D := (col A z).erase y
  let W := fun j => (col A p ∩ avoidLines A j).card
  have hD : Disjoint D (col A p) := by
    apply disjoint_left.mpr
    intro j hj hjp
    obtain ⟨hne, hjz⟩ := mem_erase.mp hj
    exact hne (hf.row_eq hzp (mem_col.mp hjz) (mem_col.mp hjp) hyz hyp)
  have hu := hd.sum_u_add_outside hb (D ∪ col A p)
  have ht : (∑ j ∈ D, u q A j) + u q A y = F q A z :=
    sum_erase_add _ _ (mem_col.mpr hyz)
  rw [sum_union hD, ← F] at hu
  change (k q : ℤ) - kappa A i p - v q A p + ((∑ j ∈ D.erase i, W j : ℕ) : ℤ) ≤ _ at hsum
  constructor
  · intro j hj
    have hzero : (X q A \ (D ∪ col A p)).card = 0 := by omega
    have hj' := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero) hj
    exact (mem_union.mp hj').symm.imp mem_col.mp (fun h => mem_col.mp (mem_erase.mp h).2)
  · intro l hl j hj havoid
    have hpos : 0 < W l := card_pos.mpr ⟨j, mem_inter.mpr ⟨hj, havoid⟩⟩
    have hle : W l ≤ ∑ a ∈ D.erase i, W a := single_le_sum (fun _ _ => Nat.zero_le _) hl
    omega

private structure Pencil (q : ℕ) (A : Board (n q)) (i p y z : Fin (n q)) : Prop where
  hf : Free A
  hb : Bounded (k q) A
  hp : Path A i p y z
  hv : v q A p = 1
  hz : v q A z = 0
  support : ∀ j ∈ X q A, (j,p) ∈ A ∨ (j,z) ∈ A
  hits : ∀ h ∈ spokes A i y z, ∀ j ∈ col A p, j ∉ avoidLines A h

private theorem Pencil.meet (H : Pencil q A i p y z) (hh : h ∈ spokes A i y z)
    {l} (hl : l ∈ col A p) : ∃ a ∈ row A h, a ∈ row A l := by
  have hne : h ≠ l := fun e => spoke_blank H.hf H.hp hh (e.symm ▸ mem_col.mp hl)
  exact not_disjoint_iff.mp (fun hn => H.hits h hh l hl (mem_avoidLines.mpr ⟨hne, hn⟩))

private theorem Pencil.full_avoiders (H : Pencil q A i p y z) (hh : h ∈ spokes A i y z) :
    fullAvoidLines q A h = avoidLines A h := by
  ext j
  rw [mem_fullAvoidLines, and_iff_left_iff_imp]
  intro hj
  apply u_eq_zero_iff.mp
  apply H.hb.u_eq_zero
  intro hX
  rcases H.support j hX with hjp | hjz
  · exact H.hits h hh j (mem_col.mpr hjp) hj
  · exact disjoint_left.mp (mem_avoidLines.mp hj).2
      (mem_row.mpr (spoke_mem hh).2.2) (mem_row.mpr hjz)

private theorem Pencil.spoke_size (H : Pencil q A i p y z) (hh : h ∈ spokes A i y z) :
    u q A h + ((row A h ∩ missedPoints A p).card : ℤ) = 1 := by
  have hz : Disjoint (col A p) (avoidLines A h) :=
    disjoint_left.mpr (H.hits h hh)
  have hh' := H.hf.avoid_through (q := q) (spoke_blank H.hf H.hp hh)
  rw [disjoint_iff_inter_eq_empty.mp hz, card_empty, H.hv] at hh'
  omega

private theorem Pencil.not_clean (H : Pencil q A i p y z) (hh : h ∈ spokes A i y z)
    (hJ : J q A h = 0) (hu : u q A h = 0) : False := by
  have hm := H.spoke_size hh
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (row A h ∩ missedPoints A p).card by omega)
  obtain ⟨hxh, hxp⟩ := mem_inter.mp hx
  have hfull : v q A x = 0 := H.hb.v_eq_zero (disjoint_left.mp (J_eq_zero_iff.mp hJ) hxh)
  have ho : Ordinary q A h x := by
    refine ⟨hxh, hfull, ?_⟩
    intro j hj hjh hxj
    rcases H.support j hj with hjp | hjz
    · exact (mem_missedPoints.mp hxp).2 j hjp (mem_row.mp hxj)
    · have e := H.hf.col_eq hjh (mem_row.mp hxj) (mem_row.mp hxh) hjz (spoke_mem hh).2.2
      exact (mem_missedPoints.mp hxp).2 y H.hp.2.2.2.2.2 (e.symm ▸ H.hp.2.2.2.2.1)
  have hc := ho.card_missedPoints H.hf H.hb
  have hut := H.hf.unique_avoid (u_eq_zero_iff.mp hu) (H.hb.E_eq_zero hJ)
  obtain ⟨l, hl, _⟩ := hut
  obtain ⟨b, hb, hbl⟩ := ho.hit H.hf (j := l) (by rwa [H.full_avoiders hh])
  have hpx := mem_missedPoints.mpr (mem_missedPoints.mp hxp).symm
  have e := (card_le_one_iff (s := missedPoints A x)).mp (by omega) hb hpx
  exact H.hits h hh l (mem_col.mpr (mem_row.mp (e ▸ hbl))) hl

private theorem Pencil.pencil_size (H : Pencil q A i p y z) {l}
    (hl : l ∈ col A p) (hne : l ≠ y) : u q A l ≤ 1 := by
  have hz : z ∉ (row A l).erase p := by
    intro ha
    exact hne (H.hf.row_eq H.hp.2.2.1 (mem_row.mp (mem_erase.mp ha).2)
      (mem_col.mp hl) H.hp.2.2.2.2.1 H.hp.2.2.2.2.2)
  have hle : (spokes A i y z).card ≤ ((row A l).erase p).card := by
    apply H.hf.pencil_le (fun _ hh => mem_col.mpr (spoke_mem hh).2.2) hz
    intro m hm
    obtain ⟨a, ham, hal⟩ := H.meet hm hl
    have hne' : a ≠ p := fun e => spoke_blank H.hf H.hp hm (e ▸ mem_row.mp ham)
    exact ⟨a, mem_erase.mpr ⟨hne', hal⟩, ham⟩
  rw [spoke_count H.hp H.hz, card_erase_of_mem (mem_row.mpr (mem_col.mp hl))] at hle
  have hpos : 0 < (row A l).card := card_pos.mpr ⟨p, mem_row.mpr (mem_col.mp hl)⟩
  unfold u rowDeg
  omega

private theorem Pencil.other_line (H : Pencil q A i p y z) (hh : h ∈ spokes A i y z)
    {a j} (ha : a ∈ row A h) (haz : a ≠ z) (hj : j ∈ X q A) (hjne : j ≠ h)
    (hja : (j,a) ∈ A) : j ∈ col A p ∧ j ≠ y := by
  have hn : (j,z) ∉ A :=
    fun hjz => hjne (H.hf.row_eq haz hja hjz (mem_row.mp ha) (spoke_mem hh).2.2)
  exact ⟨mem_col.mpr ((H.support j hj).resolve_right hn),
    fun e => hn (e.symm ▸ H.hp.2.2.2.2.1)⟩

private theorem Pencil.low_weight (H : Pencil q A i p y z) (hh : h ∈ spokes A i y z)
    {a} (ha : a ∈ row A h) (haz : a ≠ z) : F q A a ≤ 2 := by
  have hap : a ≠ p := fun he => spoke_blank H.hf H.hp hh (he ▸ mem_row.mp ha)
  let D := (col A a).erase h ∩ X q A
  have hsub : D ⊆ col A a ∩ col A p := by
    intro j hj
    obtain ⟨he, hX⟩ := mem_inter.mp hj
    obtain ⟨hne, hcol⟩ := mem_erase.mp he
    exact mem_inter.mpr ⟨hcol, (H.other_line hh ha haz hX hne (mem_col.mp hcol)).1⟩
  have hc := (card_le_card hsub).trans (free_iff_cols.mp H.hf a p hap)
  have hle : ∑ j ∈ D, u q A j ≤ ∑ _j ∈ D, (1 : ℤ) := by
    apply sum_le_sum
    intro j hj
    obtain ⟨he, hX⟩ := mem_inter.mp hj
    obtain ⟨hne, hcol⟩ := mem_erase.mp he
    obtain ⟨hp, hny⟩ := H.other_line hh ha haz hX hne (mem_col.mp hcol)
    exact H.pencil_size hp hny
  have heq : ∑ j ∈ D, u q A j = ∑ j ∈ (col A a).erase h, u q A j := by
    apply sum_subset inter_subset_left
    exact fun _ he hn => H.hb.u_eq_zero fun hx => hn (mem_inter.mpr ⟨he, hx⟩)
  rw [heq, sum_const, nsmul_eq_mul, mul_one] at hle
  have hu := H.spoke_size hh
  rw [F, ← sum_erase_add _ _ (mem_col.mpr (mem_row.mp ha))]
  omega

private theorem Pencil.exists_spoke (H : Pencil q A i p y z)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) :
    ∃ h ∈ spokes A i y z, J q A h = 0 := by
  by_contra hn
  have hsub : spokes A i y z ⊆ col A z := fun _ hh => mem_col.mpr (spoke_mem hh).2.2
  have hle : (spokes A i y z).card ≤ (Y q A).card := by
    apply H.hf.pencil_le hsub (fun hz => (mem_Y.mp hz).ne H.hz.symm)
    intro l hl
    have hpos : 0 < J q A l := Nat.pos_of_ne_zero (fun e => hn ⟨l, hl, e⟩)
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    exact ⟨a, (mem_inter.mp ha).2, (mem_inter.mp ha).1⟩
  rw [spoke_count H.hp H.hz] at hle
  have hS := hd.S_le H.hb
  unfold S at hS
  omega

private theorem Pencil.ordinary_spoke (H : Pencil q A i p y z)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hh : h ∈ spokes A i y z)
    (hJ : J q A h = 0) : ∃ a, Ordinary q A h a := by
  have hsub : ¬ ((col A p).erase y ⊆ X q A) := by
    intro hsub
    have hc := (card_le_card hsub).trans (hd.R_le H.hb)
    rw [card_erase_of_mem (mem_col.mpr H.hp.2.2.2.2.2)] at hc
    have hv := H.hv
    unfold v colDeg at hv
    omega
  obtain ⟨l, hl, hX⟩ := not_subset.mp hsub
  obtain ⟨hly, hlp⟩ := mem_erase.mp hl
  obtain ⟨a, ha, hal⟩ := H.meet hh hlp
  have haz : a ≠ z := fun e => hly (H.hf.row_eq H.hp.2.2.1
    (e ▸ mem_row.mp hal) (mem_col.mp hlp) H.hp.2.2.2.2.1 H.hp.2.2.2.2.2)
  have hap : a ≠ p := fun e => spoke_blank H.hf H.hp hh (e ▸ mem_row.mp ha)
  refine ⟨a, ha, H.hb.v_eq_zero (disjoint_left.mp (J_eq_zero_iff.mp hJ) ha), ?_⟩
  intro j hj hjne hja
  have hjp := (H.other_line hh ha haz hj hjne (mem_row.mp hja)).1
  have e := H.hf.row_eq hap (mem_row.mp hja) (mem_col.mp hjp) (mem_row.mp hal) (mem_col.mp hlp)
  exact hX (e ▸ hj)

private theorem Pencil.many (H : Pencil q A i p y z) (hq : 7 ≤ q)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hh : h ∈ spokes A i y z)
    (hJ : J q A h = 0) (hu : u q A h = 1) : ∃ b, (h,b) ∉ A ∧ 4 ≤ r q A h b := by
  obtain ⟨a, ha⟩ := H.ordinary_spoke hd hδ hh hJ
  by_contra hn
  have hle : (fullAvoidLines q A h).card ≤ ∑ _b ∈ missedPoints A a, (3 : ℕ) := by
    apply (ha.cover H.hf).trans
    apply sum_le_sum
    intro b hb
    exact Nat.le_of_not_gt (fun hgt => hn ⟨b, off_row ha.1 hb, hgt⟩)
  rw [H.full_avoiders hh, sum_const, Nat.nsmul_eq_mul] at hle
  have hc := ha.card_missedPoints H.hf H.hb
  have hcount := H.hf.card_avoidLines (q := q) h
  rw [hu, mul_one, H.hb.E_eq_zero hJ] at hcount
  have hk : 8 ≤ k q := Nat.succ_le_succ hq
  omega

private theorem Pencil.unique (H : Pencil q A i p y z) (hs : Saturated A)
    (hh : h ∈ spokes A i y z) (hJ : J q A h = 0) {b} (he : (h,b) ∉ A)
    (hr : 4 ≤ r q A h b) : kappa A h b = 1 ∧ ∃ L, Path A h b L z := by
  have hz : ∀ ⦃L a⦄, Path A h b L a → a = z := by
    intro L a hp
    obtain ⟨_, _, _, hha, hLa, hLb⟩ := hp
    have ha := mem_row.mpr hha
    have hv := H.hb.v_eq_zero (disjoint_left.mp (J_eq_zero_iff.mp hJ) ha)
    have hj : a ∉ missedPoints A b := fun hm => (mem_missedPoints.mp hm).2 L hLb hLa
    have hle := r_le_F H.hf he ha hv hj
    by_contra hn
    have := H.low_weight hh ha hn
    omega
  have hpos := H.hf.saturated_iff.mp hs h b he
  obtain ⟨L, a, hp⟩ := kappa_pos_iff.mp hpos
  refine ⟨le_antisymm ?_ hpos, L, hz hp ▸ hp⟩
  apply card_le_one_iff.mpr
  rintro ⟨l, w⟩ ⟨m, c⟩ hl hm
  have h1 : Path A h b l w := mem_paths.mp hl
  have h2 : Path A h b m c := mem_paths.mp hm
  have e := (hz h1).trans (hz h2).symm
  subst c
  exact Prod.ext (H.hf.row_eq h1.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2 h2.2.2.2.2.1 h2.2.2.2.2.2) rfl

/-- The dual pencil equality puts every deficient point on the original
connector. Another spoke would then be clean. -/
private theorem Pencil.finish (H : Pencil q A i p y z)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hu : UnitBoth q A)
    (hJ : J q A h = 0) (hh1 : u q A h = 1)
    {b L} (hκ : kappa A h b = 1) (hp : Path A h b L z) : False := by
  have hL := (hu h b hp.1 hκ L z hp).1 hh1
  have hdual := (pencil_equality H.hf.transpose (bounded_transpose_iff.mpr H.hb)
    (defect_transpose_iff.mpr hd) hδ (path_transpose_iff.mpr hp)
    ((kappa_transpose A h b).trans hκ) ((v_transpose q A h).trans hh1)
    ((v_transpose q A L).trans hL)).1
  rw [X_transpose] at hdual
  have hY : ∀ a ∈ Y q A, (L,a) ∈ A := by
    intro a ha
    rcases hdual a ha with hha | hLa
    · exact False.elim (disjoint_left.mp (J_eq_zero_iff.mp hJ)
        (mem_row.mpr (mem_transpose.mp hha)) ha)
    · exact mem_transpose.mp hLa
  have hyp := hY p (mem_Y.mpr (by rw [H.hv]; omega))
  have e := H.hf.row_eq H.hp.2.2.1 hp.2.2.2.2.1 hyp H.hp.2.2.2.2.1 H.hp.2.2.2.2.2
  subst L
  have hn : ¬ (spokes A i y z ⊆ X q A) := by
    intro hw
    have hc := (card_le_card hw).trans (hd.R_le H.hb)
    rw [spoke_count H.hp H.hz] at hc
    omega
  obtain ⟨l, hl, hX⟩ := not_subset.mp hn
  apply H.not_clean hl _ (H.hb.u_eq_zero hX)
  apply J_eq_zero_iff.mpr
  apply disjoint_left.mpr
  intro a ha hYa
  have he := H.hf.col_eq (spoke_mem hl).2.1 (mem_row.mp ha) (hY a hYa)
    (spoke_mem hl).2.2 H.hp.2.2.2.2.1
  exact (mem_Y.mp (he ▸ hYa : z ∈ Y q A)).ne H.hz.symm

/-- Start at a deficit-one point. The return trip in `Pencil.finish`
uses the row implication of `UnitBoth`. -/
public theorem unit_col_two (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hs : Saturated A) (hu : UnitBoth q A)
    {i p : Fin (n q)} (he : (i,p) ∉ A) (hv : v q A p = 1) : 2 ≤ kappa A i p := by
  have hpos := hf.saturated_iff.mp hs i p he
  by_contra hn
  have hk : kappa A i p = 1 := by omega
  obtain ⟨y, z, hp⟩ := kappa_pos_iff.mp hpos
  have hz := (hu i p he hk y z hp).2 hv
  obtain ⟨hX, hhit⟩ := pencil_equality hf hb hd hδ hp hk hv hz
  have H : Pencil q A i p y z := ⟨hf, hb, hp, hv, hz, hX, hhit⟩
  obtain ⟨h, hh, hJ⟩ := H.exists_spoke hd hδ
  have hh1 : u q A h = 1 := by
    have hne : u q A h ≠ 0 := H.not_clean hh hJ
    have hnn := hb.u_nonneg h
    have hsize := H.spoke_size hh
    omega
  obtain ⟨b, he', hr⟩ := H.many hq hd hδ hh hJ hh1
  obtain ⟨hκ, L, hp'⟩ := H.unique hs hh hJ he' hr
  exact H.finish hd hδ hu hJ hh1 hκ hp'

/-- The row version exchanges the two implications of `UnitBoth`. -/
public theorem unit_two (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hs : Saturated A) (hu : UnitBoth q A)
    {i p : Fin (n q)} (he : (i,p) ∉ A) (hi : u q A i = 1) : 2 ≤ kappa A i p := by
  have hs' : Saturated (transpose A) := by
    apply hf.transpose.saturated_iff.mpr
    intro a j hj
    rw [kappa_transpose]
    exact hf.saturated_iff.mp hs j a (mt mem_transpose.mpr hj)
  rw [← kappa_transpose]
  exact unit_col_two hq hf.transpose (bounded_transpose_iff.mpr hb)
    (defect_transpose_iff.mpr hd) hδ hs' (swap_unit hu) (mt mem_transpose.mp he)
    ((v_transpose q A i).trans hi)

end Grid.LargeProof
