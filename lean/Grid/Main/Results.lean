module

public import Grid.Main.CorollaryA
import Grid.Long.Results
import Grid.Restore.Results
import Grid.Plane.Witness

/-! Boundary obstructions and the exact threshold. -/

public section

namespace Grid

variable {q d : ℕ} {A : Board (n q)}

/-- Increasing the allowed deficit asks for completions on more boards. -/
theorem good_antitone (q : ℕ) : Antitone (Good q) := by
  intro a b hab hg A hf he
  exact hg A hf (he.trans (Nat.add_le_add_left hab _))

/-- The adjacent test in Exact characterizes a greatest good deficit. -/
theorem exact_iff_greatest :
    Exact q d ↔ Good q d ∧ ∀ t, Good q t → t ≤ d := by
  constructor
  · rintro ⟨hg, hn⟩
    refine ⟨hg, fun t ht => ?_⟩
    by_contra h
    exact hn (good_antitone q (show d + 1 ≤ t by omega) ht)
  · rintro ⟨hg, hmax⟩
    exact ⟨hg, fun h => Nat.not_succ_le_self d (hmax _ h)⟩

/-- A long axis uses Appendix A. In the bounded case both exceptions have R = S,
so the split can be restored in the given orientation. -/
theorem Boundary (hq : 7 ≤ q) (hf : Free A) (he : e A = P q + 3)
    (hn : ¬ ∃ B, Completes (k q) A B) : HasPlane q := by
  by_cases hb : Bounded (k q) A
  · obtain ⟨hd, hx⟩ := hb.exception_of_failure hq hf he.ge hn
    have hrs : S q A ≤ R q A := by
      rcases hx.2 with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> omega
    exact hx.hasPlane hq hf hb hd (by unfold k; omega) le_rfl hrs
  · exact LongPlane hq hf he.ge hb

/-- In the absence of a plane the boundary is also good. -/
theorem good_of_not_hasPlane (hq : 7 ≤ q) (hp : ¬ HasPlane q) : Good q (q - 2) := by
  intro A hf he
  rw [k_mul_n, k, ← e] at he
  by_cases h : e A = P q + 3
  · by_contra hn
    exact hp (Boundary hq hf h hn)
  apply CA hq A hf
  rw [k_mul_n, k, ← e]
  omega

/-- Corollary B. The three-cell witness obstructs the next good threshold. -/
theorem CB (hq : 7 ≤ q) : Exact q (q - 3) ↔ HasPlane q := by
  have hnext : q - 3 + 1 = q - 2 := by omega
  constructor
  · intro hex
    by_contra hp
    exact hex.2 (hnext.symm ▸ good_of_not_hasPlane hq hp)
  · intro hp
    refine ⟨CA hq, fun hg => ?_⟩
    obtain ⟨A, hf, he, hu⟩ := PlaneWitness hq hp
    obtain ⟨B, hc⟩ := hg A hf (by rw [k_mul_n, k, ← e, he]; omega)
    exact hu hc.bounded

theorem Boundary7 {A : Board 58} (hf : Free A) (he : e A = 459)
    (hn : ¬ ∃ B, Completes 8 A B) : HasPlane 7 :=
  Boundary (q := 7) (by decide) hf he hn

theorem Boundary12 {A : Board 158} (hf : Free A) (he : e A = 2044)
    (hn : ¬ ∃ B, Completes 13 A B) : HasPlane 12 :=
  Boundary (q := 12) (by decide) hf he hn

theorem good7_of_not_hasPlane (hp : ¬ HasPlane 7) : Good 7 5 :=
  good_of_not_hasPlane (by decide) hp

theorem good12_of_not_hasPlane (hp : ¬ HasPlane 12) : Good 12 10 :=
  good_of_not_hasPlane (by decide) hp

theorem CB7 : Exact 7 4 ↔ HasPlane 7 := CB (q := 7) (by decide)

theorem CB12 : Exact 12 9 ↔ HasPlane 12 := CB (q := 12) (by decide)

end Grid
