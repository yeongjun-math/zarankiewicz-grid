module

public import Grid.Paths.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Count the missing rows of the classes. When only one or two classes
are incomplete, retain exactly one label per nonempty final class. -/

@[expose] public section

namespace Grid.Long
open Finset

variable {R I : Type} [Fintype R] [DecidableEq I]

def fiber (c : R → I) (i : I) : Finset R :=
  univ.filter fun a => c a = i

@[simp] theorem mem_fiber {c : R → I} {i : I} {a : R} :
    a ∈ fiber c i ↔ c a = i := by
  simp [fiber]

variable [Fintype I]

def full (q : ℕ) (c : R → I) : Finset I :=
  univ.filter fun i => (fiber c i).card = q - 1

@[simp] theorem mem_full {q : ℕ} {c : R → I} {i : I} :
    i ∈ full q c ↔ (fiber c i).card = q - 1 := by
  simp [full]

/-- Each full label accounts for exactly q−1 rows. -/
theorem card_full_rows (q : ℕ) (c : R → I) :
    (univ.filter fun a => c a ∈ full q c).card = (full q c).card * (q - 1) := by
  let F := full q c
  rw [card_eq_sum_card_fiberwise (f := c) (s := univ.filter fun a => c a ∈ F)
    (t := F) (fun _ h => (mem_filter.mp h).2)]
  apply sum_const_nat
  intro i hi
  have he : ((univ.filter fun a => c a ∈ F).filter fun a => c a = i) = fiber c i := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_fiber]
    exact ⟨And.right, fun ha => ⟨ha.symm ▸ hi, ha⟩⟩
  rw [he]
  exact mem_full.mp hi

/-- The total shortfall is q−1. Each incomplete class consumes at least
one unit, including each of the classes other than a specified j. -/
theorem count_full {q : ℕ} (hq : 7 ≤ q) (hR : Fintype.card R = q ^ 2 - 1)
    (hI : Fintype.card I = q + 2) (c : R → I) (hle : ∀ i, (fiber c i).card ≤ q - 1) :
    3 ≤ (full q c).card ∧ (full q c).card ≤ q + 1 ∧
    ∀ j, j ∉ full q c → q - 1 - (fiber c j).card + 2 ≤ (full q c).card := by
  let b (i : I) := q - 1 - (fiber c i).card
  let S := univ \ full q c
  have hsum : ∑ i ∈ S, b i = q - 1 := by
    have hrows : ∑ i, (fiber c i).card = Fintype.card R :=
      (card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ)
        (fun _ _ => mem_univ _)).symm.trans card_univ
    have hb : ∑ i ∈ full q c, b i = 0 := by
      apply sum_eq_zero
      intro i hi
      exact Nat.sub_eq_zero_of_le (mem_full.mp hi).ge
    have ht : ∑ i, (b i + (fiber c i).card) = Fintype.card I * (q - 1) := by
      rw [← card_univ]
      exact sum_const_nat fun i _ => Nat.sub_add_cancel (hle i)
    rw [sum_add_distrib, ← sum_sdiff (subset_univ (full q c)), hb, Nat.add_zero,
      hrows, hI, hR, Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.two_mul, ← Nat.pow_two] at ht
    have hs : 7 * 7 ≤ q ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hq hq
    unfold S
    omega
  have hsize : S.card = q + 2 - (full q c).card := by
    rw [show S = univ \ full q c from rfl, card_sdiff_of_subset (subset_univ _), card_univ, hI]
  have hpos : 0 < S.card := by
    by_contra hn
    rw [card_eq_zero.mp (by omega : S.card = 0), sum_empty] at hsum
    omega
  have lower (T : Finset I) (hT : T ⊆ S) : T.card ≤ ∑ i ∈ T, b i := by
    calc
      T.card = ∑ _i ∈ T, 1 := by simp
      _ ≤ ∑ i ∈ T, b i := by
        apply sum_le_sum
        intro i hi
        have hm := (mem_sdiff.mp (hT hi)).2
        rw [mem_full] at hm
        have := hle i
        unfold b
        omega
  have hbound := lower S (Subset.refl _)
  refine ⟨by omega, by omega, ?_⟩
  intro j hj
  have hjS : j ∈ S := mem_sdiff.mpr ⟨mem_univ _, hj⟩
  have hrest := lower (S.erase j) (erase_subset _ _)
  rw [card_erase_of_mem hjS] at hrest
  have hadd := S.sum_erase_add b hjS
  change b j + 2 ≤ _
  omega

private theorem relabel {q : ℕ} (c : R → I) {J : Type} [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J = k q) (f : R → J) (hsize : ∀ j, (fiber f j).card = q - 1)
    (hpair : ∀ a b, f a = f b → c a = c b ∨ (c a ∉ full q c ∧ c b ∉ full q c)) :
    ∃ d : R → Fin (k q), (∀ i, (fiber d i).card = q - 1) ∧
      ∀ a b, d a = d b → c a = c b ∨ (c a ∉ full q c ∧ c b ∉ full q c) := by
  let g := Fintype.equivFinOfCardEq hJ
  refine ⟨fun a => g (f a), ?_, fun a b h => hpair a b (g.injective h)⟩
  intro i
  obtain ⟨j, rfl⟩ := g.surjective i
  simpa only [fiber, g.injective.eq_iff] using hsize j

/-- For s=1 the incomplete class is empty. For s=2 the rows of the
two incomplete classes together have size q−1 and receive one label. -/
theorem regroup {q : ℕ} (hq : 7 ≤ q) (hR : Fintype.card R = q ^ 2 - 1)
    (hI : Fintype.card I = q + 2) (c : R → I) (hle : ∀ i, (fiber c i).card ≤ q - 1)
    (hsmall : q ≤ (full q c).card) :
    ∃ d : R → Fin (k q), (∀ i, (fiber d i).card = q - 1) ∧
      ∀ a b, d a = d b → c a = c b ∨ (c a ∉ full q c ∧ c b ∉ full q c) := by
  let F := full q c
  have hcap : F.card ≤ q + 1 := (count_full hq hR hI c hle).2.1
  have hcount : (univ.filter fun a => c a ∈ F).card = F.card * (q - 1) :=
    card_full_rows q c
  change q ≤ F.card at hsmall
  rcases show F.card = q + 1 ∨ F.card = q by omega with h | h
  · -- s = 1
    rw [h, Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.one_mul, ← Nat.pow_two] at hcount
    have hall : (univ.filter fun a => c a ∈ F) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ, hR, hcount]
      omega
    have hc (a : R) : c a ∈ F := (mem_filter.mp (hall.symm ▸ mem_univ a :
        a ∈ univ.filter fun x => c x ∈ F)).2
    let f : R → ↥F := fun a => ⟨c a, hc a⟩
    apply relabel c (by rw [Fintype.card_coe, h, k]) f
    · intro i
      have he : fiber f i = fiber c i.val := by ext a; simp [f, Subtype.ext_iff]
      rw [he]
      exact mem_full.mp i.property
    · exact fun _ _ hab => Or.inl (congrArg Subtype.val hab)
  · -- s = 2
    rw [h, Nat.mul_sub, Nat.mul_one, ← Nat.pow_two] at hcount
    let f : R → Option ↥F := fun a => if ha : c a ∈ F then some ⟨c a, ha⟩ else none
    apply relabel c (by rw [Fintype.card_option, Fintype.card_coe, h, k]) f
    · rintro (_ | i)
      · have he : fiber f none = univ.filter fun a => c a ∉ F := by
          ext a
          by_cases ha : c a ∈ F <;> simp [f, ha]
        rw [he]
        have hs := card_filter_add_card_filter_not (s := univ) (fun a => c a ∈ F)
        rw [card_univ, hR, hcount] at hs
        have hqq : q ≤ q ^ 2 := by
          rw [Nat.pow_two]
          exact Nat.le_mul_of_pos_right q (by omega)
        omega
      · have he : fiber f (some i) = fiber c i.val := by
          ext a
          by_cases ha : c a ∈ F
          · simp [f, ha, Subtype.ext_iff]
          · have hn : c a ≠ i.val := fun h => ha (h.symm ▸ i.property)
            simp [f, ha, hn]
        rw [he]
        exact mem_full.mp i.property
    · intro a b hab
      by_cases ha : c a ∈ F <;> by_cases hb : c b ∈ F <;>
        simp [f, ha, hb, Subtype.ext_iff] at hab
      · exact Or.inl hab
      · exact Or.inr ⟨ha, hb⟩

end Grid.Long
