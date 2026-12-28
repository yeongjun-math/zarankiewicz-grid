module

public import Grid.Local.Ordinary

/-! Counting full avoiding lines and the points missed by every ordinary point. -/

@[expose] public section

namespace Grid

variable {q δ : ℕ} {A : Board (n q)} {i j x p : Fin (n q)}

def fullAvoidLines (q : ℕ) (A : Board (n q)) (i : Fin (n q)) : Finset (Fin (n q)) :=
  (avoidLines A i).filter fun j => rowDeg A j = k q

def commonMissed (q : ℕ) (A : Board (n q)) (i : Fin (n q)) : Finset (Fin (n q)) :=
  Finset.univ.filter fun p => ∀ x ∈ ordinaryPoints q A i, p ∈ missedPoints A x

@[simp] theorem mem_fullAvoidLines :
    j ∈ fullAvoidLines q A i ↔ j ∈ avoidLines A i ∧ rowDeg A j = k q :=
  Finset.mem_filter

@[simp] theorem mem_commonMissed :
    p ∈ commonMissed q A i ↔ ∀ x, Ordinary q A i x → p ∈ missedPoints A x := by
  simp [commonMissed]

theorem Ordinary.common_subset (hx : Ordinary q A i x) :
    commonMissed q A i ⊆ missedPoints A x :=
  fun _ hp => mem_commonMissed.mp hp x hx

theorem Free.card_fullAvoidLines (hf : Free A) (hb : Bounded (k q) A) (i) :
    ((fullAvoidLines q A i).card : ℤ) + ((avoidLines A i ∩ X q A).card : ℤ) =
      1 + ((k q : ℤ) - 1) * u q A i + E q A i := by
  have he : fullAvoidLines q A i = avoidLines A i \ X q A := by
    ext j
    rw [mem_fullAvoidLines, Finset.mem_sdiff, ← u_eq_zero_iff]
    exact and_congr_right fun _ =>
      ⟨fun h hj => (mem_X.mp hj).ne h.symm, fun h => hb.u_eq_zero h⟩
  rw [he, ← Nat.cast_add, Finset.card_sdiff_add_card_inter, hf.card_avoidLines]

theorem Free.kappa_full_lower (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (he : (i,p) ∉ A) (hp : colDeg A p = k q) : k q ≤ kappa A i p + 1 + δ := by
  have h := hf.kappa_add_card_missed he
  have hle : (row A i ∩ missedPoints A p).card ≤ (missedPoints A p).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hc := Noncollinear hf hp
  have hu := hd.F_add_u_le hb he
  unfold u at hu
  omega

/-- Through any point at most k−1 lines avoid i. A full point outside i
has a joining path by the actual deficit bound. -/
theorem Free.avoid_through_le (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ + 2 ≤ k q) (i p) : (col A p ∩ avoidLines A i).card ≤ k q - 1 := by
  by_cases he : (i,p) ∈ A
  · have h : Disjoint (col A p) (avoidLines A i) := by
      apply Finset.disjoint_left.mpr
      intro j hj ha
      exact Finset.disjoint_left.mp (mem_avoidLines.mp ha).2
        (mem_row.mpr he) (mem_row.mpr (mem_col.mp hj))
    rw [Finset.disjoint_iff_inter_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _
  have h := hf.kappa_add_card_avoid he
  have hc := hb.2 p
  by_cases hp : colDeg A p = k q
  · have := hf.kappa_full_lower hb hd he hp
    omega
  · omega

theorem Ordinary.hit (hx : Ordinary q A i x) (hf : Free A) (hj : j ∈ fullAvoidLines q A i) :
    ∃ p ∈ missedPoints A x, p ∈ row A j := by
  obtain ⟨ha, hfull⟩ := mem_fullAvoidLines.mp hj
  have h := hf.missed_on_avoiding hx.1 ha hfull
  rw [hx.2.1] at h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (show 0 < (row A j ∩ missedPoints A x).card by omega)
  exact ⟨p, (Finset.mem_inter.mp hp).2, (Finset.mem_inter.mp hp).1⟩

/-- Direct 15 (A5). Each full avoiding line is counted at least once. -/
theorem Ordinary.cover (hx : Ordinary q A i x) (hf : Free A) :
    (fullAvoidLines q A i).card ≤
      ∑ p ∈ missedPoints A x, (col A p ∩ fullAvoidLines q A i).card := by
  apply le_trans _ Finset.card_biUnion_le
  apply Finset.card_le_card
  intro j hj
  obtain ⟨p, hp, hjp⟩ := hx.hit hf hj
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_inter.mpr
    ⟨mem_col.mpr (mem_row.mp hjp), hj⟩⟩

/-- The large-incidence test in direct 15 §4.1. -/
theorem Free.mem_common_of_many (hf : Free A) (hb : Bounded (k q) A)
    (hp : 1 + u q A i < ((col A p ∩ fullAvoidLines q A i).card : ℤ)) :
    p ∈ commonMissed q A i := by
  apply mem_commonMissed.mpr
  intro x hx
  by_contra hn
  have h := hf.pencil_le (Finset.inter_subset_left (s₁ := col A p) (s₂ := fullAvoidLines q A i))
    hn (fun _ hj => hx.hit hf (Finset.mem_inter.mp hj).2)
  have := hx.card_missedPoints hf hb
  omega

/-- Write C for the whole intersection. For p in Pₓ outside C choose an ordinary y
with p outside Pᵧ. Every full avoiding line through p disjoint from C must use a
different point of Pᵧ outside C. This works directly with the whole family. -/
theorem Ordinary.common_cover_bound (hx : Ordinary q A i x) (hf : Free A)
    (hb : Bounded (k q) A) (hd : Defect q A δ) (hδ : δ + 2 ≤ k q) :
    (fullAvoidLines q A i).card ≤ (commonMissed q A i).card * (k q - 1) +
      (missedPoints A x \ commonMissed q A i).card ^ 2 := by
  let C := commonMissed q A i
  let D := C.biUnion fun p => col A p ∩ avoidLines A i
  let L := fullAvoidLines q A i \ D
  have hD : D.card ≤ C.card * (k q - 1) :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => hf.avoid_through_le hb hd hδ i p)
  have hit : ∀ y, Ordinary q A i y → ∀ j ∈ L, ∃ p ∈ missedPoints A y \ C, p ∈ row A j := by
    intro y hy j hj
    obtain ⟨hfull, hnd⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨p, hp, hjp⟩ := hy.hit hf hfull
    have hnc : p ∉ C := fun h => hnd (Finset.mem_biUnion.mpr
      ⟨p, h, Finset.mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hjp), (mem_fullAvoidLines.mp hfull).1⟩⟩)
    exact ⟨p, Finset.mem_sdiff.mpr ⟨hp, hnc⟩, hjp⟩
  let T := missedPoints A x \ C
  have hL : L ⊆ T.biUnion (fun p => L ∩ col A p) := by
    intro j hj
    obtain ⟨p, hp, hjp⟩ := hit x hx j hj
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_inter.mpr ⟨hj, mem_col.mpr (mem_row.mp hjp)⟩⟩
  have hbnd : ∀ p ∈ T, (L ∩ col A p).card ≤ T.card := by
    intro p hp
    have hn : ∃ y, Ordinary q A i y ∧ p ∉ missedPoints A y := by
      by_contra h
      exact (Finset.mem_sdiff.mp hp).2 (mem_commonMissed.mpr
        fun y hy => Decidable.byContradiction fun hm => h ⟨y, hy, hm⟩)
    obtain ⟨y, hy, hpy⟩ := hn
    have he : (missedPoints A y \ C).card = T.card := by
      have hyc := Finset.card_sdiff_add_card_eq_card hy.common_subset
      have hxc := Finset.card_sdiff_add_card_eq_card hx.common_subset
      have := hx.card_missedPoints hf hb
      have := hy.card_missedPoints hf hb
      unfold T C
      omega
    rw [← he]
    exact hf.pencil_le Finset.inter_subset_right
      (fun h => hpy (Finset.mem_sdiff.mp h).1)
      (fun j hj => hit y hy j (Finset.mem_inter.mp hj).1)
  have hsq : L.card ≤ T.card * T.card :=
    (Finset.card_le_card hL).trans (Finset.card_biUnion_le_card_mul _ _ _ hbnd)
  rw [sq]
  exact (Finset.card_le_card_sdiff_add_card (s := fullAvoidLines q A i) (t := D)).trans
    ((Nat.add_comm _ _).le.trans (Nat.add_le_add hD hsq))

private theorem cover_arithmetic {t b c e w : ℤ} (hc : 0 ≤ c)
    (ht : t ≤ b - 4) (hw : w < b - 4 + e)
    (h : 1 + (b - 1) * t + e ≤ c * (b - 1) + (1 + t - c) ^ 2 + w) : t ≤ c := by
  by_contra hn
  have hs : 0 ≤ (t - c - 1) * (b - 4 - (t - c)) := mul_nonneg (by omega) (by omega)
  have he : 1 + (b - 1) * t + e - (c * (b - 1) + (1 + t - c) ^ 2 + w) =
      (t - c - 1) * (b - 4 - (t - c)) + (b - 4 + e - w) := by ring
  omega

/-- The common intersection lower bound under the strict inequality of direct
14 (5). It does not assume Drow or a choice of orientation. The empty family
has intersection univ. -/
theorem Free.common_lower (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 2 ≤ k q) (ht : u q A i ≤ (k q : ℤ) - 4)
    (hw : ((avoidLines A i ∩ X q A).card : ℤ) < (k q : ℤ) - 4 + E q A i) :
    u q A i ≤ ((commonMissed q A i).card : ℤ) := by
  by_cases ho : ∃ x, Ordinary q A i x
  · obtain ⟨x, hx⟩ := ho
    have h := Nat.cast_le (α := ℤ) |>.mpr (hx.common_cover_bound hf hb hd hδ)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k q),
      Nat.cast_one, Nat.cast_pow] at h
    have hs : ((missedPoints A x \ commonMissed q A i).card : ℤ) =
        1 + u q A i - ((commonMissed q A i).card : ℤ) := by
      have := Finset.card_sdiff_add_card_eq_card hx.common_subset
      have := hx.card_missedPoints hf hb
      omega
    rw [hs] at h
    apply cover_arithmetic (by omega) ht hw
    rw [← hf.card_fullAvoidLines hb i]
    exact add_le_add h le_rfl
  · have he : commonMissed q A i = Finset.univ := by
      ext p
      simp only [mem_commonMissed, Finset.mem_univ, iff_true]
      exact fun x hx => (ho ⟨x, hx⟩).elim
    rw [he, Finset.card_univ, Fintype.card_fin]
    have hk : k q ≤ n q := by unfold k n N; omega
    omega

theorem Free.common_lower_dual (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 2 ≤ k q) (ht : v q A p ≤ (k q : ℤ) - 4)
    (hw : ((missedPoints A p ∩ Y q A).card : ℤ) < (k q : ℤ) - 4 + F q A p) :
    v q A p ≤ ((commonMissed q (Grid.transpose A) p).card : ℤ) := by
  have h := hf.transpose.common_lower (bounded_transpose_iff.mpr hb)
    (defect_transpose_iff.mpr hd) hδ (i := p)
  simp only [u_transpose, avoidLines_transpose, X_transpose, E_transpose] at h
  exact h ht hw

/-- Under δ ≤ k−3, t ≥ 2 or a positive E suffices for deficient lines in
the range t ≤ k−4. This does not discard the separate unit-line case. -/
theorem Free.common_lower_of_deficient (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hδ : δ + 3 ≤ k q) (hi : i ∈ X q A)
    (ht : u q A i ≤ (k q : ℤ) - 4) (h : 2 ≤ u q A i ∨ 0 < E q A i) :
    u q A i ≤ ((commonMissed q A i).card : ℤ) := by
  apply hf.common_lower hb hd (by omega) ht
  have hw := hf.sum_F_sub_le hb hd (Finset.empty_subset (row A i))
  rw [Finset.sum_empty, zero_add] at hw
  have := hb.J_le_E i
  have := mem_X.mp hi
  omega

/-- In particular the same lower bound holds for each pair, including x = y. -/
theorem Ordinary.inter_lower {y : Fin (n q)} (hx : Ordinary q A i x) (hy : Ordinary q A i y)
    (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ) (hδ : δ + 2 ≤ k q)
    (ht : u q A i ≤ (k q : ℤ) - 4)
    (hw : ((avoidLines A i ∩ X q A).card : ℤ) < (k q : ℤ) - 4 + E q A i) :
    u q A i ≤ ((missedPoints A x ∩ missedPoints A y).card : ℤ) := by
  apply (hf.common_lower hb hd hδ ht hw).trans
  exact Int.ofNat_le.mpr (Finset.card_le_card (Finset.subset_inter hx.common_subset hy.common_subset))

end Grid
