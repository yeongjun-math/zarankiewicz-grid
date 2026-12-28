module

public import Grid.Induction.Moves
public import Grid.Exception.Results
public import Grid.Small.Results
public import Grid.Large.Results

/-! Completion outside the two numerical exceptions, by strong induction
on the actual deficit plus the two support sizes (direct 16, Part II). -/

namespace Grid

variable {q δ : ℕ} {A : Board (n q)}

/-- The zero case needs no insertion and no orientation. -/
public theorem Defect.regular_of_zero (hd : Defect q A 0) (hb : Bounded (k q) A) :
    Regular (k q) A := by
  have hu : ∑ i, u q A i = 0 := hd.sum_u
  have hv : ∑ p, v q A p = 0 := hd.sum_v
  exact ⟨fun i => u_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb.u_nonneg j)).mp hu i (Finset.mem_univ _)),
    fun p => v_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hb.v_nonneg r)).mp hv p (Finset.mem_univ _))⟩

namespace Induction

/-- Both orders of the axes are allowed at every smaller measure. -/
private def Below (q m : ℕ) : Prop :=
  ∀ {B : Board (n q)} {d : ℕ}, d + R q B + S q B < m →
    Free B → Bounded (k q) B → Defect q B d → d ≤ k q - 3 → ¬ Exception q B d →
    ∃ C, Completes (k q) B C

private theorem outside (hs : 4 < R q A + S q A) : ¬ Exception q A δ := by
  rintro ⟨_, ⟨hr, hc⟩ | ⟨hr, hc⟩⟩ <;> omega

/-- This argument no longer needs an order on the support sizes or a row
vacancy hypothesis. It can therefore be used on either axis after Large. -/
private theorem exchange_contradiction (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hub : δ ≤ k q - 3) (hl : k q ≤ R q A + S q A)
    (ih : Below q (δ + R q A + S q A)) {i p y z : Fin (n q)}
    (hp : Path A i p y z) (hone : kappa A i p = 1)
    (hi : u q A i = 1) (hy : 0 < u q A y) : False := by
  let B := insert (i,p) (A.erase (y,p))
  obtain ⟨hfB, _, hrev, hκ⟩ := hf.exchange hp hone
  obtain ⟨hbB, hdB, hR, hS⟩ := exchange_step hb hd hp hi hy
  have hk : 8 ≤ k q := Nat.succ_le_succ hq
  have hs : R q B + S q B + 1 = R q A + S q A := by
    rw [Nat.add_right_comm, hR, hS]
  have hlt : δ + R q B + S q B < δ + R q A + S q A := by omega
  have hremain : k q - 1 ≤ R q B + S q B := by omega
  have hn : ¬ Exception q B δ := outside (lt_of_lt_of_le (by omega) hremain)
  obtain ⟨C, hc⟩ := ih hlt hfB hbB hdB hub hn
  -- The reversed path survives in any free extension of B, so the old cell stays blank.
  have he : (y,p) ∉ C := hrev.notMem_of_free hc.1 hc.2.1
  have hnew : (C \ B).card = δ := hc.card_sdiff hdB
  have hu : kappa C y p ≤ 1 + δ := kappa_le_one_add hc.1 hc.2.1 he hκ hnew.le
  have hgap : 1 + δ ≤ k q - 2 := by omega
  have hlo : k q - 1 ≤ kappa C y p := (Paths hc.2.1 hc.2.2 he).1
  omega

private theorem oriented (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hpos : 1 ≤ δ) (hub : δ ≤ k q - 3) (hn : ¬ Exception q A δ)
    (hrs : S q A ≤ R q A) (ih : Below q (δ + R q A + S q A)) :
    ∃ C, Completes (k q) A C := by
  have hD := (Drow_iff_not_exception hq hf hb hd hpos hub hrs).mpr hn
  rcases lt_or_ge (R q A + S q A) (k q) with hs | hl
  · exact Small hq hf hb hd hpos hub hrs hs hD
  by_cases hsat : Saturated A
  · have hbad : ¬ UnitBoth q A := Large hq hf hb hd hpos hub hrs hl hD hsat
    exfalso
    apply hbad
    intro i p _ hone y z hp
    constructor
    · intro hi
      by_contra hy
      have := hb.u_nonneg y
      exact exchange_contradiction hq hf hb hd hub hl ih hp hone hi (by omega)
    · intro hp₁
      by_contra hz
      -- Only a violation of the column implication calls for the transposed move.
      have ht : Below q (δ + R q (transpose A) + S q (transpose A)) := by
        rw [R_transpose, S_transpose, Nat.add_right_comm]
        exact ih
      have hlt : k q ≤ R q (transpose A) + S q (transpose A) := by
        rw [R_transpose, S_transpose, Nat.add_comm]
        exact hl
      have := hb.v_nonneg z
      exact exchange_contradiction hq hf.transpose (bounded_transpose_iff.mpr hb)
        (defect_transpose_iff.mpr hd) hub hlt ht (path_transpose_iff.mpr hp)
        ((kappa_transpose A i p).trans hone) ((u_transpose q A p).trans hp₁)
        (by rw [u_transpose]; omega)
  · have hk : 8 ≤ k q := Nat.succ_le_succ hq
    obtain ⟨B, hAB, hfB, hbB, hdB, hs₁, hs₂⟩ := insert_step hf hb hd hpos (by omega) hsat
    have hlt : δ - 1 + R q B + S q B < δ + R q A + S q A := by omega
    have hremain : k q - 2 ≤ R q B + S q B := by omega
    have hnB : ¬ Exception q B (δ - 1) := outside (lt_of_lt_of_le (by omega) hremain)
    obtain ⟨C, hc⟩ := ih hlt hfB hbB hdB (by omega) hnB
    exact ⟨C, hAB.trans hc.1, hc.2⟩

private theorem all_below (hq : 7 ≤ q) (m : ℕ) : Below q m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro A δ hlt hf hb hd hub hn
    rcases Nat.eq_zero_or_pos δ with hzero | hpos
    · subst δ
      exact ⟨A, Finset.Subset.refl _, hf, hd.regular_of_zero hb⟩
    rcases le_total (S q A) (R q A) with hrs | hsr
    · exact oriented hq hf hb hd hpos hub hn hrs (ih _ hlt)
    have ht : ¬ Exception q (transpose A) δ := by
      rintro ⟨he, hs⟩
      rw [R_transpose, S_transpose] at hs
      exact hn ⟨he, hs.imp And.symm And.symm⟩
    have hlt' : δ + R q (transpose A) + S q (transpose A) < m := by
      rw [R_transpose, S_transpose, Nat.add_right_comm]
      exact hlt
    obtain ⟨C, hc⟩ := oriented hq hf.transpose (bounded_transpose_iff.mpr hb)
      (defect_transpose_iff.mpr hd) hpos hub ht (by rwa [S_transpose, R_transpose]) (ih _ hlt')
    have hback := hc.transpose
    rw [transpose_transpose] at hback
    exact ⟨transpose C, hback⟩

end Induction

/-- Direct 16, Part II. The input axes are fixed, with no order assumption.
The bound also covers the already regular case. -/
public theorem completes_of_not_exception (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hub : δ ≤ k q - 3) (hn : ¬ Exception q A δ) :
    ∃ B, Completes (k q) A B :=
  Induction.all_below hq (δ + R q A + S q A + 1) (Nat.lt_succ_self _) hf hb hd hub hn

end Grid
