module

public import Grid.Large.OrdinaryFiber
public import Grid.Large.OrdinaryPartner
public import Grid.Large.OrdinarySum
public import Grid.Large.UnitObservation

/-! Direct 15 §3.1. Count the deficient lines left after covering the full
points of a row with no ordinary point. Assign the other points using (A7).
Only the original row inequality is used. -/

namespace Grid.LargeProof

open Finset

variable {q δ : ℕ} {A : Board (n q)} {i x y z : Fin (n q)}

private def otherLines (q : ℕ) (A : Board (n q)) (i : Fin (n q)) :=
  ((X q A).erase i).filter fun y => Disjoint (row A y) (row A i \ Y q A)

private def cost (q : ℕ) (A : Board (n q)) (i x : Fin (n q)) : ℤ :=
  ((col A x ∩ X q A).erase i).card

private theorem cost_nonneg (q : ℕ) (A : Board (n q)) (i x : Fin (n q)) :
    0 ≤ cost q A i x := Int.natCast_nonneg _

private theorem cost_le_other (hf : Free A) (hx : x ∈ row A i ∩ Y q A) :
    cost q A i x ≤ ((otherLines q A i).card : ℤ) := by
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hne, hj'⟩ := mem_erase.mp hj
  obtain ⟨hjx, hX⟩ := mem_inter.mp hj'
  obtain ⟨hix, hY⟩ := mem_inter.mp hx
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hX⟩, disjoint_left.mpr ?_⟩
  intro p hp hp'
  obtain ⟨hip, hnp⟩ := mem_sdiff.mp hp'
  have he := hf.col_eq hne (mem_col.mp hjx) (mem_row.mp hix) (mem_row.mp hp) (mem_row.mp hip)
  exact hnp (he ▸ hY)

private theorem full_covered (hb : Bounded (k q) A) (hn : ¬ ∃ x, Ordinary q A i x)
    (hz : z ∈ row A i \ Y q A) : ∃ j ∈ X q A, j ≠ i ∧ z ∈ row A j := by
  obtain ⟨hiz, hY⟩ := mem_sdiff.mp hz
  by_contra h
  exact hn ⟨z, hiz, hb.v_eq_zero hY, fun j hj hji hjz => h ⟨j, hj, hji, hjz⟩⟩

private theorem other_budget (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ + 3 ≤ k q) (hn : ¬ ∃ x, Ordinary q A i x) :
    (∑ j ∈ otherLines q A i, u q A j) + 3 ≤ J q A i := by
  let W := row A i \ Y q A
  let O := otherLines q A i
  have hw : W.card ≤ (X q A \ insert i O).card := by
    apply hf.transpose.pencil_le (x := i) (by rw [col_transpose]; exact sdiff_subset)
      (fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _))
    intro z hz
    obtain ⟨j, hj, hji, hjz⟩ := full_covered hb hn hz
    have hjo : j ∉ O := fun h => disjoint_left.mp (mem_filter.mp h).2 hjz hz
    refine ⟨j, mem_sdiff.mpr ⟨hj, fun h => hjo ((mem_insert.mp h).resolve_left hji)⟩, ?_⟩
    rw [row_transpose]
    exact mem_col.mpr (mem_row.mp hjz)
  have hni : i ∉ O := fun h => notMem_erase _ _ (mem_filter.mp h).1
  have hu := hd.sum_u_add_outside hb (insert i O)
  rw [sum_insert hni] at hu
  have hc : W.card + J q A i = rowDeg A i := card_sdiff_add_card_inter _ _
  have he : u q A i = (k q : ℤ) - rowDeg A i := rfl
  change (∑ j ∈ O, u q A j) + 3 ≤ J q A i
  omega

private theorem cost_le_F (hb : Bounded (k q) A) (hx : x ∈ row A i) :
    cost q A i x ≤ F q A x - u q A i := by
  have hc := hb.card_inter_X_le ((col A x).erase i)
  have he : (col A x).erase i ∩ X q A = (col A x ∩ X q A).erase i := by
    ext
    simp only [mem_erase, mem_inter, and_assoc]
  rw [he] at hc
  have hu := sum_erase_add (col A x) (u q A) (mem_col.mpr (mem_row.mp hx))
  unfold cost F
  omega

private theorem full_cost (hb : Bounded (k q) A) (hn : ¬ ∃ x, Ordinary q A i x)
    (hz : z ∈ row A i \ Y q A) : 1 ≤ F q A z - u q A i := by
  obtain ⟨j, hj, hji, hjz⟩ := full_covered hb hn hz
  have h : 0 < ((col A z ∩ X q A).erase i).card :=
    card_pos.mpr ⟨j, mem_erase.mpr ⟨hji, mem_inter.mpr ⟨mem_col.mpr (mem_row.mp hjz), hj⟩⟩⟩
  apply le_trans _ (cost_le_F hb (mem_sdiff.mp hz).1)
  unfold cost
  omega

/-- Keep the total deficit in the pencils at full points for the exceptional
case, where one cannot afford to count their supporting lines twice. -/
private theorem pencil_budget (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ) (i) :
    (∑ t ∈ row A i \ Y q A, (F q A t - u q A i)) +
      (∑ t ∈ row A i ∩ Y q A, (F q A t - u q A i)) + u q A i ≤ δ := by
  have hp : row A i \ (row A i ∩ Y q A) = row A i \ Y q A := by
    ext t
    simp only [mem_sdiff, mem_inter]
    exact ⟨fun h => ⟨h.1, fun ht => h.2 ⟨h.1, ht⟩⟩, fun h => ⟨h.1, fun ht => h.2 ht.2⟩⟩
  rw [← hp, sum_sdiff inter_subset_left]
  have h := hf.sum_F_sub_le hb hd (i := i) (Finset.Subset.refl _)
  omega

private theorem total_cost (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ + 3 ≤ k q) (hn : ¬ ∃ x, Ordinary q A i x) :
    (∑ t ∈ row A i ∩ Y q A, cost q A i t) + 3 ≤ J q A i := by
  have h := pencil_budget hf hb hd i
  have hW := sum_le_sum (fun _ ht => full_cost hb hn ht)
  rw [sum_const, nsmul_eq_mul, mul_one] at hW
  have hP := sum_le_sum (s := row A i ∩ Y q A) (fun _ ht => cost_le_F hb (mem_inter.mp ht).1)
  have hc : (row A i \ Y q A).card + J q A i = rowDeg A i := card_sdiff_add_card_inter _ _
  have hu : u q A i = (k q : ℤ) - rowDeg A i := rfl
  omega

/-- If the assigned line meets i at a full point z, the two pencils at
x and z leave enough deficit elsewhere to force 2bₓ > B. -/
private theorem exceptional_cost (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ + 3 ≤ k q) (hD : Drow q A) (hi : i ∈ X q A)
    (hn : ¬ ∃ x, Ordinary q A i x) (hx : x ∈ row A i ∩ Y q A)
    (he : (y,x) ∉ A) (hk : (kappa A y x : ℤ) ≤ cost q A i x + 2)
    (hyz : z ∈ row A y) (hz : z ∈ row A i \ Y q A) :
    (∑ t ∈ row A i ∩ Y q A, cost q A i t) < 2 * cost q A i x := by
  let W := row A i \ Y q A
  let P := row A i ∩ Y q A
  have hiz := mem_row.mp (mem_sdiff.mp hz).1
  have hix := mem_row.mp (mem_inter.mp hx).1
  have hp : Path A y x i z :=
    ⟨he, fun h => he (h ▸ hix), fun h => he (h ▸ mem_row.mp hyz), mem_row.mp hyz, hiz, hix⟩
  have hA := pencil_avoid_le hf hp (hb.v_eq_zero (mem_sdiff.mp hz).2)
  have hB := pencil_budget hf hb hd i
  rw [← sum_erase_add _ _ hz, ← sum_erase_add _ _ hx] at hB
  have hW := sum_le_sum (s := W.erase z) fun _ ht =>
    full_cost hb hn (mem_erase.mp ht).2
  rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (show z ∈ W from hz)] at hW
  have hP := sum_le_sum (s := P.erase x) fun _ ht =>
    cost_le_F hb (mem_inter.mp (mem_erase.mp ht).2).1
  have hcost := sum_erase_add P (cost q A i) hx
  have hc : W.card + J q A i = rowDeg A i := card_sdiff_add_card_inter _ _
  have hu : u q A i = (k q : ℤ) - rowDeg A i := rfl
  have hv := hd.v_add_S_le hb x
  have hD' := hD i hi
  unfold W P at *
  omega

/-- The ordinary points needed for Direct 15 exist on every deficient
line. Saturation and the ordering of the support sizes are not needed here. -/
public theorem exists_ordinary (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ + 3 ≤ k q) (hD : Drow q A) (hi : i ∈ X q A) : ∃ x, Ordinary q A i x := by
  by_contra hn
  have hB := total_cost hf hb hd hδ hn
  have hU := other_budget hf hb hd hδ hn
  have hnon := sum_nonneg (s := row A i ∩ Y q A) (fun t _ => cost_nonneg q A i t)
  have hJ : (3 : ℤ) ≤ J q A i := by omega
  let pred := fun x y => (y,x) ∉ A ∧ kappa A y x + (if y ∈ avoidLines A i then 1 else 0) ≤
    ((col A x ∩ X q A).erase i).card + 2
  refine ordinary_assignment hJ rfl (fun t _ => cost_nonneg q A i t) hB
    (fun _ ht => cost_le_other hf ht) ?_ hU pred ?_ ?_
  · intro y hy
    have := mem_X.mp (mem_erase.mp (mem_filter.mp hy).1).2
    omega
  · intro x hx hlight
    have hbx : ((col A x ∩ X q A).erase i).card + 3 ≤ J q A i := by
      have h := single_le_sum (f := cost q A i) (fun t _ => cost_nonneg q A i t) hx
      unfold cost at h hB
      omega
    obtain ⟨y, hy⟩ := ordinary_partner hf hb hd hδ hi hx hbx
    have hne : y ≠ i := fun h => hy.1 (h.symm ▸ mem_row.mp (mem_inter.mp hx).1)
    have hX : y ∈ X q A := by
      by_contra hny
      have hu := hb.u_eq_zero hny
      have ht : ∀ t ∈ ({x} : Finset _), pred t y := by simpa [pred] using hy
      have h := ordinary_fiber hf hb hd hδ (singleton_subset_iff.mpr hx) ht hne
        (by rw [hu, card_singleton]; simp)
      rw [hu, card_singleton, Nat.cast_one, sub_zero, one_mul, sum_singleton] at h
      omega
    refine ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hX⟩, disjoint_left.mpr ?_⟩, hy⟩
    intro z hyz hz
    have hk : (kappa A y x : ℤ) ≤ cost q A i x + 2 := by
      have := hy.2
      unfold cost
      omega
    exact (exceptional_cost hf hb hd hδ hD hi hn hx hy.1 hk hyz hz).not_ge hlight
  · intro y hy T hsub ht
    exact ordinary_fiber hf hb hd hδ hsub ht (mem_erase.mp (mem_filter.mp hy).1).1

end Grid.LargeProof
