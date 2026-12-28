module

public import Grid.Long.Geometry
public import Grid.Long.Count

/-! The missing class argument. Compare the partners met in distinct omitted
sets by projecting them back to the omitted set of one fixed full class. -/

public section
namespace Grid.Long
open Finset

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {q : ℕ} {A : Inc X X} {c : X → I} {a b p : X} {i j l : I}

omit [Fintype I] [DecidableEq X] in
theorem disjoint_fibers (c : X → I) (h : i ≠ j) : Disjoint (fiber c i) (fiber c j) :=
  disjoint_left.mpr fun _ hi hj => h ((mem_fiber.mp hi).symm.trans (mem_fiber.mp hj))

namespace Square
variable (g : Square q A) (sep : ∀ i, Pack A (fiber c i)) (hI : Fintype.card I = q + 2)

include g sep

/-- Every incomplete row has a disjoint partner in a different class. -/
private theorem partner (ha : c a ∉ full q c) : ∃ b ∈ apart A a, c b ≠ c a := by
  have hle := g.pack_le (sep (c a))
  rw [mem_full] at ha
  have hlt : (fiber c (c a)).card < (apart A a).card := by rw [g.card_apart]; omega
  obtain ⟨b, hb, hc⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨b, hb, mt mem_fiber.mpr hc⟩

private theorem partner_incomplete (hb : b ∈ apart A a) (hne : c b ≠ c a) :
    c b ∉ full q c := by
  intro h
  have he := g.eq_apart (sep (c b)) (mem_full.mp h) (mem_fiber.mpr rfl)
  exact hne (mem_fiber.mp (he.symm ▸ apart_symm hb : a ∈ fiber c (c b))).symm

private theorem hit_class (ha : c a ∉ full q c) (hi : i ∈ full q c) :
    ∃ p ∈ holes A (fiber c i), (a,p) ∈ A :=
  g.hit (sep i) (mem_full.mp hi) fun he => ha ((mem_fiber.mp he).symm ▸ hi)

/-- At each point of a full complement on a, the partner's label is absent.
A second row of that label through the point would also avoid the partner. -/
private theorem partner_absent (hb : b ∈ apart A a) (hne : c b ≠ c a)
    (hi : i ∈ full q c) (hp : p ∈ holes A (fiber c i)) (hap : (a,p) ∈ A) :
    p ∈ holes A (fiber c (c b)) := by
  have hbi : b ∉ fiber c i := fun he =>
    g.partner_incomplete sep hb hne ((mem_fiber.mp he).symm ▸ hi)
  have hbp : (b,p) ∉ A := ((mem_apart.mp hb).resolve_left
    fun h => hne (congrArg c h.symm)) p hap
  have hu := g.unique_avoider (sep i) (mem_full.mp hi) hbi hp hbp
  apply mem_holes.mpr
  intro d hd hdp
  have had : a = d := card_le_one_iff.mp hu
    (mem_inter.mpr ⟨mem_col.mpr hap, apart_symm hb⟩)
    (mem_inter.mpr ⟨mem_col.mpr hdp, (sep (c b)).subset_apart (mem_fiber.mpr rfl) hd⟩)
  exact hne ((mem_fiber.mp hd).symm.trans (congrArg c had.symm))

include hI

/-- At p the q distinct row labels omit exactly two labels, one of them i. -/
private theorem only_other (hi : i ∈ full q c) (hj : j ∉ full q c) (hl : l ∉ full q c)
    (hp : p ∈ holes A (fiber c i)) (hpj : p ∈ holes A (fiber c j))
    (hpl : p ∈ holes A (fiber c l)) : j = l := by
  let M := ((col A p).image c)ᶜ
  have hm {t} (h : p ∈ holes A (fiber c t)) : t ∈ M := by
    apply mem_compl.mpr
    intro ht
    obtain ⟨x, hx, hxt⟩ := mem_image.mp ht
    exact mem_holes.mp h x (mem_fiber.mpr hxt) (mem_col.mp hx)
  have hinj : Set.InjOn c (↑(col A p)) := by
    intro x hx y hy h
    exact sep (c y) (mem_fiber.mpr h) (mem_fiber.mpr rfl) (mem_col.mp hx) (mem_col.mp hy)
  have hc : (M.erase i).card ≤ 1 := by
    rw [card_erase_of_mem (hm hp), show M.card = 2 by
      rw [show M = ((col A p).image c)ᶜ from rfl, card_compl, card_image_of_injOn hinj,
        hI, ← colDeg, g.reg.2, Nat.add_sub_cancel_left]]
  exact card_le_one_iff.mp hc
    (mem_erase.mpr ⟨fun h => hj (h.symm ▸ hi), hm hpj⟩)
    (mem_erase.mpr ⟨fun h => hl (h.symm ▸ hi), hm hpl⟩)

/-- The missing incomplete label on a row is independent of the full class. -/
private theorem transfer (ha : c a ∉ full q c) (hj : j ∉ full q c)
    (hi : i ∈ full q c) (hp : p ∈ holes A (fiber c i)) (hap : (a,p) ∈ A)
    (hpj : p ∈ holes A (fiber c j)) {t : I} (ht : t ∈ full q c)
    {r : X} (hr : r ∈ holes A (fiber c t)) (har : (a,r) ∈ A) :
    r ∈ holes A (fiber c j) := by
  obtain ⟨b, hb, hne⟩ := g.partner sep ha
  have he := g.only_other sep hI hi hj (g.partner_incomplete sep hb hne)
    hp hpj (g.partner_absent sep hb hne hi hp hap)
  rw [he]
  exact g.partner_absent sep hb hne ht hr har

/-- Three incomplete labels are impossible. For each full i, meet a row
of the third class l at the point of a in Y_i. Project that row to Y_t
for one fixed t. Its image must be missed by j, giving f ≤ b_j. -/
private theorem third_impossible (ha : c a ∉ full q c) (hb : b ∈ apart A a)
    (hne : c b ≠ c a) (hl : l ∉ full q c) (hla : l ≠ c a) (hlb : l ≠ c b) : False := by
  have hj := g.partner_incomplete sep hb hne
  obtain ⟨hf, _, hdef⟩ := count_full g.order g.size hI c (fun i => g.pack_le (sep i))
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (full q c).card by omega)
  let W := holes A (fiber c t) ∩ holes A (fiber c (c b))
  have hw : W.card = q - 1 - (fiber c (c b)).card :=
    g.common_holes (sep t) (mem_full.mp ht) (sep (c b))
      (disjoint_fibers c fun h => hj (h ▸ ht))
  have step (i : ↥(full q c)) :
      ∃ p z : X, ∃ r : ↥W, p ∈ holes A (fiber c i.val) ∧ (a,p) ∈ A ∧
        c z = l ∧ (z,p) ∈ A ∧ (z,r.val) ∈ A := by
    obtain ⟨p, hp, hap⟩ := g.hit_class sep ha i.property
    have hpj := g.partner_absent sep hb hne i.property hp hap
    have hpl : p ∉ holes A (fiber c l) :=
      fun h => hlb (g.only_other sep hI i.property hl hj hp h hpj)
    obtain ⟨z, hz, hzp⟩ : ∃ z, c z = l ∧ (z,p) ∈ A := by
      by_contra hn
      exact hpl (mem_holes.mpr fun z hz hzp => hn ⟨z, mem_fiber.mp hz, hzp⟩)
    have hz' : c z ∉ full q c := hz.symm ▸ hl
    obtain ⟨r, hr, hzr⟩ := g.hit_class sep hz' ht
    have hrj := g.transfer sep hI hz' hj i.property hp hzp hpj ht hr hzr
    exact ⟨p, z, ⟨r, mem_inter.mpr ⟨hr, hrj⟩⟩, hp, hap, hz, hzp, hzr⟩
  obtain ⟨p, hp⟩ := Classical.skolem.mp step
  obtain ⟨z, hz⟩ := Classical.skolem.mp hp
  obtain ⟨r, hr⟩ := Classical.skolem.mp hz
  have hinj : Function.Injective r := by
    intro i u he
    obtain ⟨hpi, hai, hzi, hiz, hir⟩ := hr i
    obtain ⟨hpu, hau, hzu, huz, hur⟩ := hr u
    rw [he] at hir
    have hez := sep l (mem_fiber.mpr hzi) (mem_fiber.mpr hzu) hir hur
    have hne' : a ≠ z i := fun h => hla (hzi.symm.trans (congrArg c h.symm))
    rw [← hez] at huz
    have hep := g.free.col_eq hne' hai hiz hau huz
    apply Subtype.ext
    by_contra h
    have hd := g.holes_disjoint (sep i.val) (mem_full.mp i.property)
      (sep u.val) (mem_full.mp u.property) (disjoint_fibers c h)
    exact disjoint_left.mp hd (hep ▸ hpi : p u ∈ holes A (fiber c i.val)) hpu
  have hlo := card_le_card_of_injective hinj
  have hup := hdef (c b) hj
  omega

omit sep hI in
private theorem count_incomplete (c : X → I) :
    (univ.filter fun x => c x ∉ full q c).card + (full q c).card * (q - 1) = q ^ 2 - 1 := by
  have h := card_filter_add_card_filter_not (s := univ) (fun x => c x ∈ full q c)
  rw [card_univ, g.size, card_full_rows, Nat.add_comm] at h
  exact h

/-- There are at most two incomplete labels. This includes the possibility
of an empty class. -/
theorem many_full : q ≤ (full q c).card := by
  by_contra hn
  have hq := g.order
  have hcount := g.count_incomplete c
  have hprod := Nat.mul_le_mul_right (q - 1) (le_of_not_ge hn)
  rw [Nat.mul_sub q, Nat.mul_one, ← Nat.pow_two] at hprod
  have hsq : q ≤ q ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right q (by omega)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (univ.filter fun x => c x ∉ full q c).card by omega)
  have ha' := (mem_filter.mp ha).2
  obtain ⟨b, hb, hne⟩ := g.partner sep ha'
  have hc : (insert (c a) (insert (c b) (full q c))).card < (univ : Finset I).card := by
    have := card_insert_le (c a) (insert (c b) (full q c))
    have := card_insert_le (c b) (full q c)
    rw [card_univ, hI]
    omega
  obtain ⟨l, _, hl⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [mem_insert, not_or] at hl
  exact g.third_impossible sep hI ha' hb hne hl.2.2 hl.1 hl.2.1

/-- For s=1 the incomplete class has no rows. For s=2 its union with
the other incomplete class exhausts the disjoint partners of each member. -/
theorem regroup_rows :
    ∃ d : X → Fin (k q), (∀ i, (fiber d i).card = q - 1) ∧ ∀ i, Pack A (fiber d i) := by
  have hfull := g.many_full sep hI
  obtain ⟨d, hd, hpair⟩ := regroup g.order g.size hI c (fun i => g.pack_le (sep i)) hfull
  refine ⟨d, hd, ?_⟩
  intro i a b p ha hb hap hbp
  rcases hpair a b ((mem_fiber.mp ha).trans (mem_fiber.mp hb).symm) with h | ⟨ha', hb'⟩
  · exact sep (c b) (mem_fiber.mpr h) (mem_fiber.mpr rfl) hap hbp
  let U := univ.filter fun x => c x ∉ full q c
  have hs : apart A a ⊆ U := by
    intro z hz
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_cases h : c z = c a
    · rwa [h]
    · exact g.partner_incomplete sep hz h
  have hu : U.card ≤ (apart A a).card := by
    have hc := g.count_incomplete c
    have hm := Nat.mul_le_mul_right (q - 1) hfull
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_two] at hm
    rw [g.card_apart]
    unfold U
    have := g.order
    omega
  have he := eq_of_subset_of_card_le hs hu
  have hba : b ∈ apart A a := he.symm ▸ (mem_filter.mpr ⟨mem_univ _, hb'⟩ : b ∈ U)
  exact (mem_apart.mp hba).resolve_right fun h => h p hap hbp

end Square
end Grid.Long
