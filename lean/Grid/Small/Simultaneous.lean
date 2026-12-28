module

public import Grid.Small.Basic

/-! Direct 14 §5.2. The new rows are defined using the original board only. -/

@[expose] public section

namespace Grid.Small

variable {q δ : ℕ} {A : Board (n q)} {i j l m x p : Fin (n q)}

/-- Only deficient rows receive the points missed by all their ordinary points. -/
def Q (q : ℕ) (A : Board (n q)) (i : Fin (n q)) : Finset (Fin (n q)) :=
  if i ∈ X q A then commonMissed q A i else ∅

def filled (q : ℕ) (A : Board (n q)) : Board (n q) :=
  Finset.univ.filter fun z => z.2 ∈ row A z.1 ∪ Q q A z.1

theorem row_filled (q : ℕ) (A : Board (n q)) (i) :
    row (filled q A) i = row A i ∪ Q q A i := by
  ext p
  rw [mem_row, filled, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

theorem subset_filled (q : ℕ) (A : Board (n q)) : A ⊆ filled q A := by
  rintro ⟨i, p⟩ hp
  rw [← mem_row, row_filled]
  exact Finset.mem_union_left _ (mem_row.mpr hp)

private theorem Q_sub (q : ℕ) (A : Board (n q)) (i) :
    Q q A i ⊆ commonMissed q A i := by
  unfold Q
  split
  · exact Finset.Subset.refl _
  · exact Finset.empty_subset _

variable (h : Hyp q A δ) (ho : ∀ i, 2 ≤ (ordinaryPoints q A i).card)
  (hy : ∀ i, commonMissed q A i ⊆ Y q A)
  (hc : ∀ i ∈ X q A, ((commonMissed q A i).card : ℤ) = u q A i)

include ho in
private theorem has_ordinary (i) : ∃ x, Ordinary q A i x := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_succ 1) (ho i))
  exact ⟨x, mem_ordinaryPoints.mp hx⟩

include ho in
theorem disjoint_Q (i) : Disjoint (row A i) (Q q A i) := by
  obtain ⟨x, hx⟩ := has_ordinary ho i
  exact Disjoint.mono_right ((Q_sub q A i).trans hx.common_subset) (disjoint_missedPoints hx.1)

include h hc in
private theorem card_Q (i) : ((Q q A i).card : ℤ) = u q A i := by
  unfold Q
  split
  · exact hc i ‹_›
  · rw [h.bound.u_eq_zero ‹_›, Finset.card_empty, Nat.cast_zero]

include h ho hc in
theorem rowDeg_filled (i) : rowDeg (filled q A) i = k q := by
  have he := card_Q h hc i
  unfold u rowDeg at he
  rw [rowDeg, row_filled, Finset.card_union_of_disjoint (disjoint_Q ho i)]
  omega

/-- A full line missing the entire new row of j. -/
private def misses (q : ℕ) (A : Board (n q)) (j l : Fin (n q)) : Prop :=
  l ∈ fullAvoidLines q A j ∧ Disjoint (row A l) (Q q A j)

include h ho hc in
private theorem unique_miss (hj : j ∈ X q A) (hl : misses q A j l) (hm : misses q A j m) :
    l = m := by
  have hit : ∀ x, Ordinary q A j x → ∃ p ∈ missedPoints A x \ Q q A j,
      p ∈ row A l ∩ row A m := by
    intro x hx
    obtain ⟨p, hp, hlp⟩ := hx.hit h.free hl.1
    obtain ⟨r, hr, hmr⟩ := hx.hit h.free hm.1
    have hs : (missedPoints A x \ Q q A j).card ≤ 1 := by
      have := Finset.card_sdiff_add_card_eq_card ((Q_sub q A j).trans hx.common_subset)
      have := hx.card_missedPoints h.free h.bound
      have := card_Q h hc j
      omega
    have hp' := Finset.mem_sdiff.mpr ⟨hp, Finset.disjoint_left.mp hl.2 hlp⟩
    have hr' := Finset.mem_sdiff.mpr ⟨hr, Finset.disjoint_left.mp hm.2 hmr⟩
    have he := Finset.card_le_one_iff.mp hs hp' hr'
    exact ⟨p, hp', Finset.mem_inter.mpr ⟨hlp, he.symm ▸ hmr⟩⟩
  by_contra hne
  -- The point of intersection would be common to every missed set, hence in Q.
  obtain ⟨x, hx⟩ := has_ordinary ho j
  obtain ⟨p, hp, hpm⟩ := hit x hx
  apply (Finset.mem_sdiff.mp hp).2
  rw [Q, ite_eq_left hj]
  refine mem_commonMissed.mpr fun y hy => ?_
  obtain ⟨r, hr, hrm⟩ := hit y hy
  have he := Finset.card_le_one_iff.mp (h.free l m hne) hrm hpm
  exact he ▸ (Finset.mem_sdiff.mp hr).1

include h ho hc in
private theorem select_point (hj : j ∈ X q A) (hi : ¬ misses q A j i) :
    ∃ x, Ordinary q A i x ∧ ∀ l, misses q A j l → x ∉ row A l := by
  by_cases hex : ∃ m, misses q A j m
  · obtain ⟨m, hm⟩ := hex
    have him : i ≠ m := fun he => hi (he.symm ▸ hm)
    have hout : ∃ x ∈ ordinaryPoints q A i, x ∉ row A m := by
      by_contra hn
      have hs : ordinaryPoints q A i ⊆ row A i ∩ row A m := by
        intro x hx
        exact Finset.mem_inter.mpr ⟨(mem_ordinaryPoints.mp hx).1,
          Decidable.byContradiction fun hn' => hn ⟨x, hx, hn'⟩⟩
      exact Nat.not_succ_le_self 1 ((ho i).trans ((Finset.card_le_card hs).trans (h.free i m him)))
    obtain ⟨x, hx, hxm⟩ := hout
    exact ⟨x, mem_ordinaryPoints.mp hx, fun l hl => unique_miss h ho hc hj hm hl ▸ hxm⟩
  · obtain ⟨x, hx⟩ := has_ordinary ho i
    exact ⟨x, hx, fun l hl => (hex ⟨l, hl⟩).elim⟩

include h hy in
/-- Other lines in the pencil meeting Qⱼ must use distinct points outside the
whole new row of i, including the points newly inserted in that row. -/
private theorem count_pencil (hx : Ordinary q A i x)
    (hout : ∀ l, misses q A j l → x ∉ row A l) :
    ((col A x ∩ avoidLines A j).erase i).card ≤ (Q q A j \ row (filled q A) i).card := by
  have hsub : (col A x ∩ avoidLines A j).erase i ⊆ col A x :=
    (Finset.erase_subset _ _).trans Finset.inter_subset_left
  have hxQ : x ∉ Q q A j := fun hxj =>
    (mem_Y.mp (hy j (Q_sub q A j hxj))).ne hx.2.1.symm
  apply h.free.pencil_le hsub (fun hx' => hxQ (Finset.mem_sdiff.mp hx').1)
  intro l hl
  obtain ⟨hli, hL⟩ := Finset.mem_erase.mp hl
  obtain ⟨hlx, hla⟩ := Finset.mem_inter.mp hL
  have hfull := u_eq_zero_iff.mp (h.bound.u_eq_zero (i := l)
    fun hX => hx.2.2 l hX hli (mem_row.mpr (mem_col.mp hlx)))
  have hex : ∃ p ∈ row A l, p ∈ Q q A j := by
    by_contra hn
    exact hout l ⟨mem_fullAvoidLines.mpr ⟨hla, hfull⟩,
      Finset.disjoint_left.mpr fun p hp hp' => hn ⟨p, hp, hp'⟩⟩ (mem_row.mpr (mem_col.mp hlx))
  obtain ⟨p, hlp, hp⟩ := hex
  refine ⟨p, Finset.mem_sdiff.mpr ⟨hp, ?_⟩, hlp⟩
  rw [row_filled]
  intro hp'
  rcases Finset.mem_union.mp hp' with hip | hiQ
  · have he := h.free.col_eq hli (mem_row.mp hlp) (mem_row.mp hip) (mem_col.mp hlx)
      (mem_row.mp hx.1)
    exact hxQ (he ▸ hp)
  · exact (mem_missedPoints.mp (hx.common_subset (Q_sub q A i hiQ))).2 l
      (mem_col.mp hlx) (mem_row.mp hlp)

include h in
private theorem erase_pencil (hij : i ≠ j) (x) :
    (col A x ∩ avoidLines A j).card + (row A i ∩ row A j).card ≤
      ((col A x ∩ avoidLines A j).erase i).card + 1 := by
  by_cases hi : i ∈ col A x ∩ avoidLines A j
  · have hd := (mem_avoidLines.mp (Finset.mem_inter.mp hi).2).2.symm
    have := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty, Finset.card_erase_of_mem hi]
    omega
  · rw [Finset.erase_eq_of_notMem hi]
    exact Nat.add_le_add_left (h.free i j hij) _

include h ho hy hc in
/-- Single insertion in the original board. A path through j would give a
point of Qᵢ already on j, leaving too few points for the avoiding pencil.
This proof precedes and does not use the bound for two enlarged rows. -/
theorem single_insert (hp : p ∈ Q q A i) :
    (i,p) ∉ A ∧ kappa A i p = 0 ∧ Free (insert (i,p) A) := by
  have he : (i,p) ∉ A := fun h' => Finset.disjoint_left.mp (disjoint_Q ho i) (mem_row.mpr h') hp
  have hi : i ∈ X q A := by
    by_contra hn
    rw [Q, ite_eq_right hn] at hp
    exact Finset.notMem_empty _ hp
  have hk : kappa A i p = 0 := by
    apply kappa_eq_zero_iff.mpr
    rintro j z ⟨_, hji, _, hiz, hjz, hjp⟩
    have hj : ¬ misses q A i j := fun hm =>
      Finset.disjoint_left.mp hm.2 (mem_row.mpr hjp) hp
    obtain ⟨x, hx, hout⟩ := select_point h ho hc hi hj
    have hxout : (i,x) ∉ A := fun hx' => hx.2.2 i hi hji.symm (mem_row.mpr hx')
    have ha := h.free.avoid_through hxout
    rw [hx.2.1, ← card_Q h hc i] at ha
    have hmeet : 0 < (row A j ∩ row A i).card :=
      Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨mem_row.mpr hjz, mem_row.mpr hiz⟩⟩
    have hused : 0 < (Q q A i ∩ row (filled q A) j).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨hp, mem_row.mpr (subset_filled q A hjp)⟩⟩
    have := Finset.card_sdiff_add_card_inter (Q q A i) (row (filled q A) j)
    have := erase_pencil h hji x
    have := count_pencil h hy hx hout
    omega
  exact ⟨he, hk, (h.free.insert_iff he).mpr hk⟩

include h ho hy hc in
/-- Direct 14 (12). For a deficient j, count old and newly inserted
intersections together using a point of i outside the exceptional line. -/
private theorem pair_of_deficient (hij : i ≠ j) (hj : j ∈ X q A) :
    (row (filled q A) i ∩ row (filled q A) j).card ≤ 1 := by
  by_cases hi : misses q A j i
  · have hfull := (mem_fullAvoidLines.mp hi.1).2
    have hiX : i ∉ X q A := fun he => (mem_X.mp he).ne (u_eq_zero_iff.mpr hfull).symm
    have hd : Disjoint (row A i) (row A j ∪ Q q A j) := by
      apply Finset.disjoint_left.mpr
      intro p hp hp'
      rcases Finset.mem_union.mp hp' with h1 | h2
      · exact Finset.disjoint_left.mp (mem_avoidLines.mp (mem_fullAvoidLines.mp hi.1).1).2 h1 hp
      · exact Finset.disjoint_left.mp hi.2 hp h2
    rw [row_filled, row_filled, show Q q A i = ∅ by rw [Q, ite_eq_right hiX], Finset.union_empty,
      Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨x, hx, hout⟩ := select_point h ho hc hj hi
  have he : (j, x) ∉ A := fun he => hx.2.2 j hj hij.symm (mem_row.mpr he)
  have hcount := count_pencil h hy hx hout
  have hs : (Q q A i ∩ row A j).card ≤ (row A j ∩ missedPoints A x).card := by
    rw [Finset.inter_comm]
    exact Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _)
      ((Q_sub q A i).trans hx.common_subset))
  have ha := h.free.avoid_through he
  rw [hx.2.1, ← card_Q h hc j] at ha
  have hd := Finset.card_sdiff_add_card_inter (Q q A j) (row (filled q A) i)
  rw [Finset.inter_comm] at hd
  have herase := erase_pencil h hij x
  have hleft : (row (filled q A) i ∩ row A j).card ≤
      (row A i ∩ row A j).card + (Q q A i ∩ row A j).card := by
    rw [row_filled, Finset.union_inter_distrib_right]
    exact Finset.card_union_le _ _
  rw [row_filled q A j, Finset.inter_union_distrib_left]
  apply (Finset.card_union_le _ _).trans
  omega

include h ho hy hc in
theorem pair_bound (hij : i ≠ j) :
    (row (filled q A) i ∩ row (filled q A) j).card ≤ 1 := by
  by_cases hj : j ∈ X q A
  · exact pair_of_deficient h ho hy hc hij hj
  by_cases hi : i ∈ X q A
  · rw [Finset.inter_comm]
    exact pair_of_deficient h ho hy hc hij.symm hi
  rw [row_filled, row_filled, Q, Q, ite_eq_right hi, ite_eq_right hj,
    Finset.union_empty, Finset.union_empty]
  exact h.free i j hij

include h ho hy hc in
/-- Simultaneous safety uses the entire new row in the pencil count. -/
theorem free_filled : Free (filled q A) := fun _ _ hij => pair_bound h ho hy hc hij

end Grid.Small
