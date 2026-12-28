module

public import Grid.Plane.Reindex

/-! Recognising a projective plane by its size, degrees and rectangle bound. -/

public section

namespace Grid

variable {q : ℕ}

/-- For fixed `i`, the other objects through its `k` neighbours form disjoint
sets of size `q`. Together they account for all `N - 1` alternatives to `i`.
Use the same count with either choice of axis. -/
private theorem full_intersections {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (s : α → Finset β) (t : β → Finset α) (hα : Fintype.card α = N q)
    (hmem : ∀ i p, p ∈ s i ↔ i ∈ t p)
    (hs : ∀ i, (s i).card = k q) (ht : ∀ p, (t p).card = k q)
    (hfree : ∀ i j, i ≠ j → (s i ∩ s j).card ≤ 1) :
    ∀ i j, i ≠ j → (s i ∩ s j).card = 1 := by
  intro i j hij
  let others (p : β) := (t p).erase i
  have hd : (↑(s i) : Set β).PairwiseDisjoint others := by
    intro p hp r hr hpr
    apply Finset.disjoint_left.mpr
    intro a hap har
    obtain ⟨hai, hap'⟩ := Finset.mem_erase.mp hap
    have har' := (Finset.mem_erase.mp har).2
    exact hpr (Finset.card_le_one.mp (hfree a i hai)
      p (Finset.mem_inter.mpr ⟨(hmem a p).2 hap', hp⟩)
      r (Finset.mem_inter.mpr ⟨(hmem a r).2 har', hr⟩))
  have hsize : ∀ p ∈ s i, (others p).card = q := by
    intro p hp
    unfold others
    rw [Finset.card_erase_of_mem ((hmem i p).1 hp), ht, k, Nat.add_sub_cancel]
  have hcover : (s i).biUnion others = Finset.univ.erase i := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨p, _, hap⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hap).1, Finset.mem_univ _⟩
    · rw [Finset.card_biUnion hd, Finset.sum_const_nat hsize, hs,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hα,
        N, Nat.add_sub_cancel, k, Nat.succ_mul, Nat.pow_two]
  have hj : j ∈ (s i).biUnion others := by
    rw [hcover]
    exact Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  obtain ⟨p, hp, hjp⟩ := Finset.mem_biUnion.mp hj
  exact Nat.le_antisymm (hfree i j hij) (Finset.card_pos.mpr
    ⟨p, Finset.mem_inter.mpr ⟨hp, (hmem j p).2 (Finset.mem_erase.mp hjp).2⟩⟩)

/-- On an N by N board the two exact intersection conditions follow from
the row rectangle bound and regularity on both axes. -/
theorem plane_of_regular_free {A : Board (N q)} (hreg : Regular (k q) A) (hf : Free A) :
    Plane q A := by
  have hmem : ∀ i p, p ∈ row A i ↔ i ∈ col A p := by simp [row, col]
  have hc : ∀ p r, p ≠ r → (col A p ∩ col A r).card ≤ 1 := by
    intro p r hpr
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_cases hij : i = j
    · exact hij
    obtain ⟨hip, hir⟩ := Finset.mem_inter.mp hi
    obtain ⟨hjp, hjr⟩ := Finset.mem_inter.mp hj
    exact (hpr (Finset.card_le_one.mp (hf i j hij)
      p (Finset.mem_inter.mpr ⟨(hmem i p).2 hip, (hmem j p).2 hjp⟩)
      r (Finset.mem_inter.mpr ⟨(hmem i r).2 hir, (hmem j r).2 hjr⟩))).elim
  exact ⟨hreg,
    full_intersections (row A) (col A) (Fintype.card_fin _) hmem hreg.1 hreg.2 hf,
    full_intersections (col A) (row A) (Fintype.card_fin _)
      (fun p i => (hmem i p).symm) hreg.2 hreg.1 hc⟩

theorem Plane.free {A : Board (N q)} (h : Plane q A) : Free A :=
  fun i j hij => (h.2.1 i j hij).le

/-- Transport a regular free incidence structure along specified enumerations. -/
theorem plane_reindex {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (f : R ≃ Fin (N q)) (g : C ≃ Fin (N q)) {A : Inc R C}
    (hreg : Regular (k q) A) (hf : Free A) : Plane q (reindex f g A) :=
  plane_of_regular_free ((regular_reindex_iff f g A).2 hreg) ((free_reindex_iff f g A).2 hf)

/-- S24 and S28 may use arbitrary finite types for their reconstructed lines
and points. No enumeration or exact pair counts need to be supplied. -/
theorem hasPlane_of_regular_free {R C : Type} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] {A : Inc R C}
    (hR : Fintype.card R = N q) (hC : Fintype.card C = N q)
    (hreg : Regular (k q) A) (hf : Free A) : HasPlane q :=
  ⟨_, plane_reindex (Fintype.equivFinOfCardEq hR) (Fintype.equivFinOfCardEq hC) hreg hf⟩

/-- The original plane supplies exactly the `P` old cells of the witness. -/
theorem Plane.marks {A : Board (N q)} (h : Plane q A) : e A = P q := by
  have hfst : Set.MapsTo Prod.fst (↑A : Set (Fin (N q) × Fin (N q)))
      (↑(Finset.univ : Finset (Fin (N q))) : Set (Fin (N q))) := by
    intro x _
    exact Finset.mem_univ x.1
  have hcount : P q = (Finset.univ : Finset (Fin (N q))).card * k q := by
    rw [P, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  rw [e, Finset.card_eq_sum_card_fiberwise hfst, hcount]
  apply Finset.sum_const_nat
  intro i _
  let f : Fin (N q) ↪ Fin (N q) × Fin (N q) := ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩
  have hf (p) : f p = (i, p) := rfl
  have heq : A.filter (fun x => x.1 = i) = (row A i).map f := by
    apply Finset.ext
    rintro ⟨j, p⟩
    by_cases hji : j = i
    · subst j
      simp [row, hf, Finset.mem_map]
    · simp [row, hf, Finset.mem_map, hji, Ne.symm hji]
  rw [heq, Finset.card_map]
  exact h.1.1 i

end Grid
