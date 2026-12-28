module

public import Grid.Main.Criterion
import Grid.Long.Results

/-! Above the boundary, the only external estimate used is the one in LongLimit. -/

namespace Grid

variable {q : ℕ} {A : Board (n q)}

/-- Both a long axis and a bounded failure would force the boundary count. -/
private theorem completes_above (hq : 7 ≤ q) (hf : Free A) (he : P q + 4 ≤ e A) :
    ∃ B, Completes (k q) A B := by
  have h₃ : P q + 3 ≤ e A := by omega
  have hb : Bounded (k q) A := by
    by_contra hu
    have := LongLimit hq hf h₃ hu
    omega
  by_contra hn
  have hd := (hb.exception_of_failure hq hf h₃ hn).1
  rw [Defect, k_mul_n] at hd
  omega

public section

/-- First obtain a completion, then identify it uniquely. -/
theorem CAunique (hq : 7 ≤ q) (hf : Free A) (he : P q + 4 ≤ e A) :
    ∃! B, Completes (k q) A B := by
  obtain ⟨B, hc⟩ := completes_above hq hf he
  exact ⟨B, hc, ((Criterion hq hf (by omega)).2 B hc).2⟩

/-- Corollary A in the frozen threshold convention. -/
theorem CA (hq : 7 ≤ q) : Good q (q - 3) := by
  intro A hf he
  apply completes_above hq hf
  rw [k_mul_n, k, ← e] at he
  omega

theorem CAunique7 {A : Board 58} (hf : Free A) (he : 460 ≤ e A) :
    ∃! B, Completes 8 A B :=
  CAunique (q := 7) (by decide) hf he

theorem CAunique12 {A : Board 158} (hf : Free A) (he : 2045 ≤ e A) :
    ∃! B, Completes 13 A B :=
  CAunique (q := 12) (by decide) hf he

theorem CA7 : Good 7 4 := CA (q := 7) (by decide)

theorem CA12 : Good 12 9 := CA (q := 12) (by decide)

end

end Grid
