module

public import Grid.Restore.Basic

/-! Direct 16 I §4. Count incidences of the two families of connecting lines
with the points off all three distinguished lines. -/

public section

namespace Grid.SplitData

open Finset

variable {q : ℕ} {A : Board (n q)} (s : SplitData q A)
variable {l x : Fin (n q)}

/-- The three distinguished lines together contain exactly `2 * k q` points. -/
theorem card_outside (hq : 7 ≤ q) : s.outside.card = (k q - 1) * (k q - 2) := by
  have h₃ : ({s.r, s.p, s.q'} : Finset _).card = 3 := by
    rw [card_insert_of_notMem (by simp [s.points.1, s.points.2.1]), card_pair s.points.2.2]
  have hz : Disjoint (s.A' ∪ s.C') s.Z' := disjoint_union_left.mpr s.parts.2
  have hn : Fintype.card (Fin (n q)) = q * q + q + 1 + 1 := by
    rw [Fintype.card_fin, n, Grid.N, Nat.pow_two]
  have hc : s.outside.card + (({s.r, s.p, s.q'} : Finset _) ∪
      (s.A' ∪ s.C' ∪ s.Z')).card = Fintype.card (Fin (n q)) := card_compl_add_card _
  rw [card_union_of_disjoint s.separate, h₃, card_union_of_disjoint hz,
    card_union_of_disjoint s.parts.1, s.size_A, s.size_C, s.size_Z, hn] at hc
  have ht := s.total
  rw [show k q - 1 = q from Nat.add_sub_cancel _ _,
    show k q - 2 = q - 1 by unfold k; omega, Nat.mul_sub, Nat.mul_one]
  unfold k at hc ht
  omega

/-- The two points of the trace are distinct and all remaining points are outside. -/
theorem card_link_outside (hf : Free A) (hl : l ∈ s.links) :
    (s.outside ∩ row A l).card = k q - 2 := by
  obtain ⟨hli, hln, _⟩ := s.mem_old.mp (s.mem_links.mp hl).1
  have hdeg : (row A l).card = k q := u_eq_zero_iff.mp (s.u_other l hli hln)
  have ht : (row A l \ s.outside).card = 2 := by
    rcases s.link_trace hf hl with ⟨c, hc, he⟩ | ⟨a, ha, he⟩
    · rw [he]
      exact card_pair fun h => disjoint_left.mp s.separate (show c ∈ _ by simp [← h])
        (by simp [hc])
    · rw [he]
      exact card_pair fun h => disjoint_left.mp s.separate (show a ∈ _ by simp [← h])
        (by simp [ha])
  have hc := card_sdiff_add_card_inter (row A l) s.outside
  rw [ht, hdeg, inter_comm] at hc
  omega

/-- Every outside point misses only one other point and hence sees at least one
of the two points to be merged. -/
private theorem link_lower (hf : Free A) (hx : x ∈ s.outside) :
    1 ≤ (s.links ∩ col A x).card := by
  obtain ⟨hxi, hxn, hxt⟩ := s.mem_outside.mp hx
  have hold {m} (hm : (m, x) ∈ A) : m ∈ s.old :=
    s.mem_old.mpr ⟨fun h => hxi (h ▸ hm), fun h => hxn (h ▸ hm), fun h => hxt (h ▸ hm)⟩
  have hxp : x ≠ s.p := fun h => hxi (h.symm ▸ mem_row.mp (by rw [s.row_i]; simp))
  have hxq : x ≠ s.q' := fun h => hxn (h.symm ▸ mem_row.mp (by rw [s.row_N]; simp))
  have hF : F q A x = 0 := by
    apply sum_eq_zero
    intro m hm
    obtain ⟨hmi, hmn, _⟩ := s.mem_old.mp (hold (mem_col.mp hm))
    exact s.u_other m hmi hmn
  have hc := hf.card_missedPoints x
  rw [s.v_other x hxp hxq, mul_zero, add_zero, hF, add_zero] at hc
  by_contra hn
  have hm {y} (hy : x ≠ y) (hy' : y = s.p ∨ y = s.q') : y ∈ missedPoints A x := by
    refine mem_missedPoints.mpr ⟨hy, fun m hmx hmy => hn (card_pos.mpr ⟨m, ?_⟩)⟩
    refine mem_inter.mpr ⟨s.mem_links.mpr ⟨hold hmx, ?_⟩, mem_col.mpr hmx⟩
    rcases hy' with rfl | rfl
    · exact .inl hmy
    · exact .inr hmy
  exact s.points.2.2 (card_le_one_iff.mp (show (missedPoints A x).card ≤ 1 by omega)
    (hm hxp (.inl rfl)) (hm hxq (.inr rfl)))

/-- Counting the same incidences by lines forces equality at every point. -/
theorem exact_cover (hq : 7 ≤ q) (hf : Free A) (hx : x ∈ s.outside) :
    ∃! l, l ∈ s.links ∧ (l, x) ∈ A := by
  have hsum : ∑ _x ∈ s.outside, 1 = ∑ x ∈ s.outside, (s.links ∩ col A x).card := by
    calc
      _ = (k q - 1) * (k q - 2) := by
        rw [sum_const, Nat.nsmul_eq_mul, mul_one, s.card_outside hq]
      _ = ∑ l ∈ s.links, (s.outside ∩ row A l).card := by
        rw [sum_const_nat (fun _ hl => s.card_link_outside hf hl), s.card_links hq hf]
      _ = _ := by
        simp only [← filter_mem_eq_inter, card_filter, mem_row, mem_col]
        rw [sum_comm]
  have hone := (sum_eq_sum_iff_of_le (fun _ hy => s.link_lower hf hy)).mp hsum x hx
  simpa only [mem_inter, mem_col] using card_eq_one_iff_existsUnique.mp hone.symm

end Grid.SplitData
