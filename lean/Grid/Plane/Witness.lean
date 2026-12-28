module

public import Grid.Plane.Regular
public import Grid.Plane.ThreeCells

/-! The sharp obstruction at P + 3, conditional on a plane of order q. -/

public section

namespace Grid

variable {q : ℕ} {A : Board (N q)}

/-- Every line misses a point, since its degree is strictly smaller than N. -/
theorem Plane.exists_nonincident (h : Plane q A) (hq : 0 < q) (i : Fin (N q)) :
    ∃ p, (i, p) ∉ A := by
  have hlt : (row A i).card < (Finset.univ : Finset (Fin (N q))).card := by
    rw [Finset.card_univ, Fintype.card_fin, ← rowDeg, h.1.1 i]
    exact Nat.add_lt_add_right (Nat.lt_add_of_pos_left (Nat.pow_pos hq)) 1
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨p, fun hip => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip⟩)⟩

/-- Both selected old indices exceed the degree bound by exactly one. -/
theorem Plane.threeCells_spec (h : Plane q A) {i p : Fin (N q)} (hip : (i, p) ∉ A) :
    Free (threeCells A i p) ∧ e (threeCells A i p) = P q + 3 ∧
    rowDeg (threeCells A i p) i.succ = k q + 1 ∧
    colDeg (threeCells A i p) p.succ = k q + 1 := by
  refine ⟨free_threeCells A i p h.free hip, ?_, ?_, ?_⟩
  · rw [e_threeCells, h.marks]
  · rw [rowDeg_threeCells, h.1.1]
  · rw [colDeg_threeCells, h.1.2]

theorem HasPlane.witness_of_pos (hp : HasPlane q) (hq : 0 < q) :
    ∃ B : Board (n q), Free B ∧ e B = P q + 3 ∧ ¬Bounded (k q) B := by
  obtain ⟨A, h⟩ := hp
  obtain ⟨p, h0p⟩ := h.exists_nonincident hq 0
  obtain ⟨hf, he, hr, _⟩ := h.threeCells_spec h0p
  refine ⟨threeCells A 0 p, hf, he, fun hb => ?_⟩
  have hle := hb.1 (Fin.succ (0 : Fin (N q)))
  exact Nat.not_succ_le_self _ (hr.ge.trans hle)

/-- The main theorem's range, with no assumption on the existence of a
regular completion or on any external extremal estimate. -/
theorem PlaneWitness (hq : 7 ≤ q) (hp : HasPlane q) :
    ∃ B : Board (n q), Free B ∧ e B = P q + 3 ∧ ¬Bounded (k q) B :=
  hp.witness_of_pos (Nat.lt_of_lt_of_le (by decide) hq)

/-- At positive orders the three-cell witness meets the threshold for
`Good q (q - 2)`. At order zero a single full row of the 2 by 2 board suffices. -/
theorem not_good_of_hasPlane (hp : HasPlane q) : ¬Good q (q - 2) := by
  have hex : ∃ B : Board (n q), Free B ∧ k q * n q ≤ B.card + (q - 2) ∧
      ¬Bounded (k q) B := by
    by_cases hq : q = 0
    · subst q
      refine ⟨{(0, 0), (0, 1)}, ?_⟩
      unfold Free Bounded
      decide
    obtain ⟨B, hf, he, hu⟩ := hp.witness_of_pos (Nat.pos_of_ne_zero hq)
    refine ⟨B, hf, ?_, hu⟩
    rw [← e, he, n, Nat.mul_add, Nat.mul_one, ← P, k]
    omega
  intro hg
  obtain ⟨B, hf, he, hu⟩ := hex
  obtain ⟨D, hsub, _, hreg⟩ := hg B hf he
  apply hu
  constructor
  · intro i
    rw [← hreg.1 i]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun p _ h => hsub h)
  · intro p
    rw [← hreg.2 p]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun i _ h => hsub h)

end Grid
