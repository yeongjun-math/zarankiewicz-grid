module

public import Grid.Large.Setup
public import Grid.Large.Lambda

/-! Direct 15 §§6.1–6.2. Count clean lines by a deficient mate and compare two unit lines. -/

public section

namespace Grid.LargeProof

variable {q δ : ℕ} {A : Board (n q)} {i x M : Fin (n q)}

/-- A unit line has at least three full points. A partner joins at most one
of these by the joint intersection bound, hence cannot itself be ordinary. -/
private theorem partner_not_ordinary (s : Setup q A δ) (hi : u q A i = 1)
    (hx : Ordinary q A i x) (hm : M ∈ X q A) {z} (hz : Ordinary q A M z) :
    z ∉ missedPoints A x := by
  intro hp
  have hX : i ∈ X q A := mem_X.mpr (by omega)
  have hcard := hx.card_missedPoints s.hf s.hb
  have hone := s.hone hX hx
  have hsplit := Finset.card_sdiff_add_card_inter (missedPoints A x) (Y q A)
  have hout : missedPoints A x ∩ Y q A ⊆ Y q A \ row A i := by
    intro p h
    obtain ⟨hmiss, hY⟩ := Finset.mem_inter.mp h
    exact Finset.mem_sdiff.mpr ⟨hY, fun hrow =>
      Finset.disjoint_left.mp (disjoint_missedPoints hx.1) hrow hmiss⟩
  have hj : J q A i < S q A := by
    have := Finset.card_le_card hout
    have h := Finset.card_sdiff_add_card_inter (Y q A) (row A i)
    rw [Finset.inter_comm] at h
    unfold J S
    omega
  have hjoin : ((row A i \ Y q A) \ missedPoints A z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, hna⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hb, hnb⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨ha, hva⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hb, hvb⟩ := Finset.mem_sdiff.mp hb
    exact (s.ht hi hx).2.2 hp hp ha hb (s.hb.v_eq_zero hva) (s.hb.v_eq_zero hvb) hna hnb
  have hmiss : ((row A i \ Y q A) ∩ missedPoints A z).card ≤ 1 := by
    refine (Finset.card_le_card ?_).trans (s.hone hm hz)
    intro a ha
    obtain ⟨har, ham⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_sdiff.mpr ⟨ham, (Finset.mem_sdiff.mp har).2⟩
  have h1 := Finset.card_sdiff_add_card_inter (row A i \ Y q A) (missedPoints A z)
  have h2 := Finset.card_sdiff_add_card_inter (row A i) (Y q A)
  have h3 := s.hd.S_le s.hb
  have h4 := s.hδ
  unfold J at hj
  unfold u rowDeg at hi
  omega

/-- Each clean line with mate M uses a full point missed by z. This point
differs from x, so these uses are distinct in the pencil through x. -/
theorem usage_le (s : Setup q A δ) (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hm : M ∈ X q A) {z} (hz : Ordinary q A M z) :
    usage q A i x M ≤ (missedPoints A z \ Y q A).card := by
  have hnp : x ∉ missedPoints A z := fun h => partner_not_ordinary s hi hx hm hz
    (mem_missedPoints.mpr (mem_missedPoints.mp h).symm)
  apply s.hf.pencil_le (x := x) _ (fun h => hnp (Finset.mem_sdiff.mp h).1)
  · intro L hL
    obtain ⟨hp, ha⟩ := Finset.mem_inter.mp hL
    obtain ⟨hfull, hj⟩ := mem_cleanLines.mp (Finset.mem_inter.mp hp).2
    obtain ⟨b, hb, hLb⟩ := hz.hit s.hf (mem_fullAvoidLines.mpr ⟨ha, hfull⟩)
    exact ⟨b, Finset.mem_sdiff.mpr ⟨hb, Finset.disjoint_left.mp (J_eq_zero_iff.mp hj) hLb⟩, hLb⟩
  · intro L hL
    exact (Finset.mem_erase.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hL).1).1).2

/-- Partition the deficient points between i, its partners, and M,
counting back the overlap with M. The remaining two terms are full. -/
private theorem partition_count {α : Type} [DecidableEq α] {I P : Finset α}
    (M Y : Finset α) (h : Disjoint I P) :
    (Y \ ((I ∪ P) ∪ M)).card + (I ∩ Y).card + (P ∩ Y).card + (M ∩ Y).card +
      ((M ∩ I) \ Y).card + (M ∩ (P \ Y)).card = Y.card + (M ∩ (I ∪ P)).card := by
  have ha := Finset.card_sdiff_add_card_inter Y ((I ∪ P) ∪ M)
  rw [Finset.inter_comm, Finset.union_inter_distrib_right] at ha
  have hb := Finset.card_union_add_card_inter ((I ∪ P) ∩ Y) (M ∩ Y)
  have hc := Finset.card_sdiff_add_card_inter (M ∩ (I ∪ P)) Y
  have he : ((I ∪ P) ∩ Y) ∩ (M ∩ Y) = M ∩ (I ∪ P) ∩ Y := by
    ext
    simp only [Finset.mem_inter]
    tauto
  rw [he] at hb
  have h1 : ((I ∪ P) ∩ Y).card = (I ∩ Y).card + (P ∩ Y).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_of_disjoint (h.mono Finset.inter_subset_left Finset.inter_subset_left)
  have h2 : ((M ∩ (I ∪ P)) \ Y).card = ((M ∩ I) \ Y).card + (M ∩ (P \ Y)).card := by
    rw [Finset.inter_union_distrib_left, Finset.union_sdiff_distrib, ← Finset.inter_sdiff_assoc]
    exact Finset.card_union_of_disjoint
      (h.mono (Finset.sdiff_subset.trans Finset.inter_subset_right)
        (Finset.sdiff_subset.trans Finset.inter_subset_right))
  omega

/-- Through x, each nonclean line avoiding M costs a distinct deficient
point off M, off i and outside the partner set. -/
private theorem nonclean_count (s : Setup q A δ) (hx : Ordinary q A i x) (M) :
    (((col A x).erase i ∩ avoidLines A M) \ cleanLines q A).card ≤
      (Y q A \ ((row A i ∪ missedPoints A x) ∪ row A M)).card := by
  apply s.hf.pencil_le (x := x) _ (fun h => (Finset.mem_sdiff.mp h).2
    (Finset.mem_union_left _ (Finset.mem_union_left _ hx.1)))
  · intro L hL
    obtain ⟨hL, hn⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hL, ha⟩ := Finset.mem_inter.mp hL
    obtain ⟨hli, hlx⟩ := Finset.mem_erase.mp hL
    have hfull : rowDeg A L = k q := u_eq_zero_iff.mp (s.hb.u_eq_zero
      (fun h => hx.2.2 L h hli (mem_row.mpr (mem_col.mp hlx))))
    have hpos : 0 < J q A L :=
      Nat.pos_of_ne_zero fun hj => hn (mem_cleanLines.mpr ⟨hfull, hj⟩)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    obtain ⟨hlp, hy⟩ := Finset.mem_inter.mp hp
    have hpi : p ∉ row A i := by
      intro hip
      have hpx := s.hf.col_eq hli (mem_row.mp hlp) (mem_row.mp hip)
        (mem_col.mp hlx) (mem_row.mp hx.1)
      subst p
      exact (mem_Y.mp hy).ne hx.2.1.symm
    have hpm : p ∉ row A M := fun h => Finset.disjoint_left.mp (mem_avoidLines.mp ha).2 h hlp
    have hpx : p ∉ missedPoints A x := fun h =>
      (mem_missedPoints.mp h).2 L (mem_col.mp hlx) (mem_row.mp hlp)
    exact ⟨p, Finset.mem_sdiff.mpr ⟨hy, by simp only [Finset.mem_union, hpi, hpx, hpm, or_self,
      not_false_eq_true]⟩, hlp⟩
  · intro L hL
    exact (Finset.mem_erase.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hL).1).1).2

/-- Direct 15 (22+), retaining both the full intersection of the unit
lines and any full partner of the first line lying on the second. -/
theorem compare_units (s : Setup q A δ) (hi : u q A i = 1) (hx : Ordinary q A i x)
    (hm : u q A M = 1) (hne : M ≠ i) {z} (hz : Ordinary q A M z) :
    J q A i + (missedPoints A x ∩ Y q A).card + J q A M + (missedPoints A z ∩ Y q A).card +
      ((row A M ∩ row A i) \ Y q A).card + (row A M ∩ (missedPoints A x \ Y q A)).card ≤
        S q A + 2 := by
  have hX : M ∈ X q A := mem_X.mpr (by omega)
  have he : (M,x) ∉ A := fun h => hx.2.2 M hX hne (mem_row.mpr h)
  have hlam := lambda_count s.hf hx he
  have hu := usage_le s hi hx hX hz
  have h1 := nonclean_count s hx M
  have h2 := partition_count (row A M) (Y q A) (disjoint_missedPoints hx.1)
  have h3 := Finset.card_sdiff_add_card_inter ((col A x).erase i ∩ avoidLines A M) (cleanLines q A)
  have h4 := Finset.card_sdiff_add_card_inter (missedPoints A z) (Y q A)
  have h5 := hz.card_missedPoints s.hf s.hb
  rw [Finset.inter_assoc, Finset.inter_comm (avoidLines A M), ← Finset.inter_assoc] at h3
  unfold usage pencil at hu
  unfold J S
  omega

end Grid.LargeProof
