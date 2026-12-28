module

public import Grid.Large.Unit
public import Grid.Large.Ordinary
public import Grid.Large.Positive
public import Grid.Large.Partners
public import Grid.Large.One
public import Grid.Large.Full
public import Grid.Large.Equality
public import Grid.Large.Last

/-! The large-sum branch of direct 15W, including equality. -/

public section

namespace Grid

open LargeProof

/-- Direct 15W in the range k ≤ R + S. Only the given row direction
needs the vacancy condition. Both implications for unit paths are used. -/
theorem Large {q δ : ℕ} {A : Board (n q)}
    (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (_hpos : 1 ≤ δ) (hupp : δ ≤ k q - 3)
    (hr : S q A ≤ R q A) (hl : k q ≤ R q A + S q A)
    (hD : Drow q A) (hs : Saturated A) (hu : UnitBoth q A) : False := by
  have hk : 8 ≤ k q := by unfold k; omega
  have hδ : δ + 3 ≤ k q := by omega
  have hR : 4 ≤ R q A := by omega
  have ht : ∀ ⦃i p⦄, (i,p) ∉ A → u q A i = 1 → 2 ≤ kappa A i p :=
    fun _ _ he hi => unit_two hq hf hb hd hδ hs hu he hi
  have hc : ∀ ⦃i p⦄, (i,p) ∉ A → i ∈ X q A → r q A i p + 3 ≤ k q :=
    fun _ _ he hi => r_bound hf hb hd hδ hR hs
      (fun _ _ he' hp => unit_col_two hq hf hb hd hδ hs hu he' hp) he hi
  have hj : ∀ ⦃i⦄, u q A i = 1 → 0 < J q A i :=
    fun _ hi => unit_pos hq hf hb hd hδ ht hi
  have hp : ∀ ⦃i⦄, u q A i = 1 → Two q A i :=
    fun _ hi => two_partners hf hb hd hδ ht hj hc hi
  have s : Setup q A δ :=
    ⟨hq, hf, hb, hd, hδ, hr, hl, fun _ hi => exists_ordinary hf hb hd hδ hD hi, hp,
      fun _ _ hi hx => at_most_one hq hf hb hd hδ hr hl hp hc hi hx⟩
  exact last_contradiction s (rigidity s (both_def s))

end Grid
