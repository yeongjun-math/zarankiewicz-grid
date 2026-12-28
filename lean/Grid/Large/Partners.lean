module

public import Grid.Large.PartnersRho

/-! Direct 15 §§4.2–4.4. The two partners of a unit line and their full intersections. -/

namespace Grid.LargeProof

open Finset

variable {q δ : ℕ} {A : Board (n q)} {i x p b z z' : Fin (n q)}

private theorem sorted_pair (hf : Free A) (hb : Bounded (k q) A)
    (hi : u q A i = 1) (hx : Ordinary q A i x) :
    ∃ p b, p ≠ b ∧ missedPoints A x = {p, b} ∧ r q A i b ≤ r q A i p := by
  have hc := hx.card_missedPoints hf hb
  obtain ⟨p, b, hne, hp⟩ := card_eq_two.mp (show (missedPoints A x).card = 2 by omega)
  rcases le_total (r q A i b) (r q A i p) with h | h
  · exact ⟨p, b, hne, hp, h⟩
  · exact ⟨b, p, hne.symm, hp.trans (pair_comm _ _), h⟩

/-- At least two full avoiding lines miss p. Every ordinary point must be
noncollinear with p and the unique intersection b of these lines. -/
private theorem same_pair (hf : Free A) (hb : Bounded (k q) A)
    (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hp : missedPoints A x = {p, b}) (hr : 3 ≤ r q A i p)
    (hρ : r q A i p + 2 ≤ (fullAvoidLines q A i).card) :
    ∀ y, Ordinary q A i y → missedPoints A y = {p, b} := by
  let L := fullAvoidLines q A i \ col A p
  have hl : 2 ≤ L.card := by
    have := card_sdiff_add_card_inter (fullAvoidLines q A i) (col A p)
    rw [inter_comm] at this
    unfold r at hρ
    unfold L
    omega
  have hh : ∀ y, Ordinary q A i y → ∀ j ∈ L, ∃ a ∈ (missedPoints A y).erase p, a ∈ row A j := by
    intro y hy j hj
    obtain ⟨hfull, hnp⟩ := mem_sdiff.mp hj
    obtain ⟨a, ha, hja⟩ := hy.hit hf hfull
    refine ⟨a, mem_erase.mpr ⟨?_, ha⟩, hja⟩
    rintro rfl
    exact hnp (mem_col.mpr (mem_row.mp hja))
  have hL : L ⊆ col A b := by
    intro j hj
    obtain ⟨a, ha, hja⟩ := hh x hx j hj
    rw [hp] at ha
    obtain ⟨hne, h⟩ := mem_erase.mp ha
    obtain rfl := mem_singleton.mp ((mem_insert.mp h).resolve_left hne)
    exact mem_col.mpr (mem_row.mp hja)
  intro y hy
  have hpy : p ∈ missedPoints A y := by
    apply hy.common_subset
    apply hf.mem_common_of_many hb
    unfold r at hr
    omega
  have hyc := hy.card_missedPoints hf hb
  have hby : b ∈ (missedPoints A y).erase p := by
    by_contra hn
    have h := hf.pencil_le hL hn (hh y hy)
    rw [card_erase_of_mem hpy] at h
    omega
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hpy (singleton_subset_iff.mpr (mem_erase.mp hby).2)
  · rw [card_pair (mem_erase.mp hby).1.symm]
    omega

/-- Full intersections involving the larger partner exclude any other
full intersection of either partner. -/
private theorem cross_eq (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q)
    (hi : u q A i = 1) (hE : 0 < E q A i)
    (hp : (i,p) ∉ A) (hB : (i,b) ∉ A)
    (hc : (fullAvoidLines q A i).card ≤ r q A i p + r q A i b)
    (hz : z ∈ row A i) (hv : v q A z = 0) (hj : z ∉ missedPoints A p)
    (hz' : z' ∈ row A i) (hv' : v q A z' = 0) (hj' : z' ∉ missedPoints A b) :
    z = z' := by
  by_contra hne
  have h := hf.sum_F_sub_le hb hd (s := {z,z'})
    (insert_subset hz (singleton_subset_iff.mpr hz'))
  rw [sum_insert (mt mem_singleton.mp hne), sum_singleton] at h
  have hm := hf.card_fullAvoidLines hb i
  rw [hi, mul_one] at hm
  have := r_le_F hf hp hz hv hj
  have := r_le_F hf hB hz' hv' hj'
  omega

/-- A full point joined to a common partner cannot be ordinary.
Its other lines cost at least one unit of deficit. -/
private theorem other_cost (hb : Bounded (k q) A) (hi : u q A i = 1)
    (hcommon : ∀ y, Ordinary q A i y → missedPoints A y = {p, b})
    (hz : z ∈ row A i) (hv : v q A z = 0) (hj : z ∉ missedPoints A b) :
    2 ≤ F q A z := by
  have hF := hb.a_le_F z
  have hi' : i ∈ col A z ∩ X q A :=
    mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hz), mem_X.mpr (by omega)⟩
  by_contra h
  have hc : (col A z ∩ X q A).card ≤ 1 := by unfold a at hF; omega
  have ho : Ordinary q A i z := by
    refine ⟨hz, hv, ?_⟩
    intro j hj hne hzj
    exact hne (card_le_one_iff.mp hc
      (mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hzj), hj⟩) hi')
  apply hj
  apply mem_missedPoints.mpr
  apply NoJoin.symm
  apply mem_missedPoints.mp
  rw [hcommon z ho]
  exact mem_insert_of_mem (mem_singleton_self _)

/-- Bound (14+) for every family of lines other than i meeting i and missing p. -/
private def ResidualBound (q : ℕ) (A : Board (n q)) (i p : Fin (n q)) : Prop :=
  ∀ D : Finset (Fin (n q)), i ∉ D → Disjoint D (col A p) →
  Disjoint D (avoidLines A i) → (∑ y ∈ D, u q A y) + (r q A i p : ℤ) +
    (if (avoidLines A i ∩ X q A).card = 0 then 1 else 2 : ℤ) ≤
    (fullAvoidLines q A i).card

/-- If the larger partner misses both full intersection points, their
other pencils are disjoint and fit into the budget (14+). -/
private theorem pencil_cost (hf : Free A) (hne : z ≠ z')
    (hz : z ∈ row A i) (hz' : z' ∈ row A i)
    (hn : z ∈ missedPoints A p) (hn' : z' ∈ missedPoints A p)
    (hρ : ResidualBound q A i p) :
    F q A z - u q A i + (F q A z' - u q A i) + (r q A i p : ℤ) +
      (if (avoidLines A i ∩ X q A).card = 0 then 1 else 2 : ℤ) ≤
      (fullAvoidLines q A i).card := by
  let L := fun a => (col A a).erase i
  have hL : Disjoint (L z) (L z') := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨hji, hjz⟩ := mem_erase.mp hj
    exact hji (hf.row_eq hne (mem_col.mp hjz) (mem_col.mp (mem_erase.mp hj').2)
      (mem_row.mp hz) (mem_row.mp hz'))
  have hi : i ∉ L z ∪ L z' := by simp [L]
  have hdp : Disjoint (L z ∪ L z') (col A p) := by
    apply disjoint_left.mpr
    intro j hj hjp
    rcases mem_union.mp hj with h | h
    · exact (mem_missedPoints.mp hn).2 j (mem_col.mp hjp) (mem_col.mp (mem_erase.mp h).2)
    · exact (mem_missedPoints.mp hn').2 j (mem_col.mp hjp) (mem_col.mp (mem_erase.mp h).2)
  have hda : Disjoint (L z ∪ L z') (avoidLines A i) := by
    apply disjoint_left.mpr
    intro j hj ha
    have h := disjoint_left.mp (mem_avoidLines.mp ha).2
    rcases mem_union.mp hj with h' | h'
    · exact h hz (mem_row.mpr (mem_col.mp (mem_erase.mp h').2))
    · exact h hz' (mem_row.mpr (mem_col.mp (mem_erase.mp h').2))
  have hsum : ∀ a ∈ row A i, (∑ y ∈ L a, u q A y) = F q A a - u q A i := by
    intro a ha
    exact eq_sub_of_add_eq (sum_erase_add _ _ (mem_col.mpr (mem_row.mp ha)))
  have h := hρ _ hi hdp hda
  rwa [sum_union hL, hsum z hz, hsum z' hz'] at h

private theorem full_intersections (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q)
    (hi : u q A i = 1) (hE : 0 < E q A i)
    (hp : (i,p) ∉ A) (hB : (i,b) ∉ A)
    (hcommon : ∀ y, Ordinary q A i y → missedPoints A y = {p, b})
    (hl : r q A i b ≤ r q A i p) (hr : r q A i p + 3 ≤ k q)
    (hc : (fullAvoidLines q A i).card ≤ r q A i p + r q A i b)
    (hρ : ResidualBound q A i p)
    ⦃a a' z z'⦄ (ha : a ∈ ({p,b} : Finset _)) (ha' : a' ∈ ({p,b} : Finset _))
    (hz : z ∈ row A i) (hz' : z' ∈ row A i) (hv : v q A z = 0) (hv' : v q A z' = 0)
    (hj : z ∉ missedPoints A a) (hj' : z' ∉ missedPoints A a') : z = z' := by
  have hcross : ∀ ⦃c t t'⦄, c ∈ ({p,b} : Finset _) →
      t ∈ row A i → t' ∈ row A i → v q A t = 0 → v q A t' = 0 →
      t ∉ missedPoints A p → t' ∉ missedPoints A c → t = t' := by
    intro c t t' hmem ht ht' hv₁ hv₂ hj₁ hj₂
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact cross_eq hf hb hd hδ hi hE hp hp (by omega) ht hv₁ hj₁ ht' hv₂ hj₂
    · exact cross_eq hf hb hd hδ hi hE hp hB hc ht hv₁ hj₁ ht' hv₂ hj₂
  by_cases hn : z ∈ missedPoints A p
  · by_cases hn' : z' ∈ missedPoints A p
    · have hab := mem_singleton.mp ((mem_insert.mp ha).resolve_left (fun h => hj (h.symm ▸ hn)))
      have hab' := mem_singleton.mp ((mem_insert.mp ha').resolve_left (fun h => hj' (h.symm ▸ hn')))
      subst a a'
      by_contra hne
      have hcost := pencil_cost hf hne hz hz' hn hn' hρ
      have hc₁ := other_cost hb hi hcommon hz hv hj
      have hc₂ := other_cost hb hi hcommon hz' hv' hj'
      have hr₁ := r_le_F hf hB hz hv hj
      have hr₂ := r_le_F hf hB hz' hv' hj'
      have hm := hf.card_fullAvoidLines hb i
      rw [hi, mul_one] at hm
      split at hcost <;> omega
    · exact (hcross ha hz' hz hv' hv hn' hj).symm
  · exact hcross ha' hz hz' hv hv' hn hj'

private theorem link_limit (hf : Free A) (hb : Bounded (k q) A) (hp : (i,p) ∉ A)
    (hu : ∀ ⦃z z'⦄, z ∈ row A i → z' ∈ row A i → v q A z = 0 → v q A z' = 0 →
      z ∉ missedPoints A p → z' ∉ missedPoints A p → z = z') :
    kappa A i p ≤ J q A i + 1 := by
  let Z := row A i \ missedPoints A p
  have h : (Z \ Y q A).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro z z' hz hz'
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hz
    obtain ⟨h₃, h₄⟩ := mem_sdiff.mp hz'
    exact hu (mem_sdiff.mp h₁).1 (mem_sdiff.mp h₃).1
      (hb.v_eq_zero h₂) (hb.v_eq_zero h₄) (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₃).2
  have hJ : (Z ∩ Y q A).card ≤ J q A i :=
    card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))
  have hK : Z.card = kappa A i p := by
    have := hf.kappa_add_card_missed hp
    have := card_sdiff_add_card_inter (row A i) (missedPoints A p)
    unfold Z
    unfold rowDeg at *
    omega
  have := card_sdiff_add_card_inter Z (Y q A)
  omega

/-- Direct 15, two-partner theorem. J = 1 is included. -/
public theorem two_partners (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q)
    (ht : ∀ ⦃i p⦄, (i,p) ∉ A → u q A i = 1 → 2 ≤ kappa A i p)
    (hpos : ∀ ⦃i⦄, u q A i = 1 → 0 < J q A i)
    (hc : ∀ ⦃i p⦄, (i,p) ∉ A → i ∈ X q A → r q A i p + 3 ≤ k q)
    (hi : u q A i = 1) : Two q A i := by
  intro x hx
  obtain ⟨p, b, hne, hpair, hl⟩ := sorted_pair hf hb hi hx
  have hp := off_row hx.1 (p := p) (by rw [hpair]; exact mem_insert_self _ _)
  have hB := off_row hx.1 (p := b) (by rw [hpair]; exact mem_insert_of_mem (mem_singleton_self _))
  have hcov : (fullAvoidLines q A i).card ≤ r q A i p + r q A i b := by
    have := hx.cover hf
    rwa [hpair, sum_insert (mt mem_singleton.mp hne), sum_singleton] at this
  have hE : 0 < E q A i := by
    have := hb.J_le_E i
    have := hpos hi
    omega
  have hm := hf.card_fullAvoidLines hb i
  rw [hi, mul_one] at hm
  have hw := hf.sum_F_sub_le hb hd (empty_subset (row A i))
  rw [sum_empty] at hw
  have hr : 3 ≤ r q A i p := by omega
  have hcp := hc hp (mem_X.mpr (by omega))
  have hρ : ResidualBound q A i p :=
    fun _ => rho_bound hf hb hd hδ hpos hi hp (ht hp hi) hr
  have hρ₂ : r q A i p + 2 ≤ (fullAvoidLines q A i).card := by
    have h := hρ ∅ (notMem_empty _) (by simp) (by simp)
    rw [sum_empty] at h
    split at h <;> omega
  have hcommon := same_pair hf hb hi hx hpair hr hρ₂
  have hu := full_intersections hf hb hd hδ hi hE hp hB hcommon hl hcp hcov hρ
  rw [hpair]
  refine ⟨fun y hy => (hcommon y hy).symm, ?_, hu⟩
  intro a ha
  have he := off_row hx.1 (p := a) (by rwa [hpair])
  refine ⟨?_, ht he hi, link_limit hf hb he (fun _ _ => hu ha ha)⟩
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl <;> omega

end Grid.LargeProof
