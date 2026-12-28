module

public import Grid.Exception.Results

/-! Direct 16 I §4. The lines retained in the restoration, and their traces
on the three distinguished lines. The two pencils share precisely T. -/

@[expose] public section

namespace Grid.SplitData

open Finset

variable {q : ℕ} {A : Board (n q)} (s : SplitData q A)
variable {l x : Fin (n q)}

/-- Points off all three distinguished lines. -/
def outside : Finset (Fin (n q)) :=
  (({s.r, s.p, s.q'} : Finset _) ∪ (s.A' ∪ s.C' ∪ s.Z'))ᶜ

/-- Lines retained when the three distinguished lines are replaced by two. -/
def old : Finset (Fin (n q)) := ({s.i, s.N, s.T} : Finset _)ᶜ

/-- Retained lines through either of the two points to be identified. -/
def links : Finset (Fin (n q)) := s.old ∩ (col A s.p ∪ col A s.q')

theorem mem_old : l ∈ s.old ↔ l ≠ s.i ∧ l ≠ s.N ∧ l ≠ s.T := by
  simp only [old, mem_compl, mem_insert, mem_singleton, not_or]

theorem mem_links : l ∈ s.links ↔ l ∈ s.old ∧ ((l, s.p) ∈ A ∨ (l, s.q') ∈ A) := by
  simp only [links, mem_inter, mem_union, mem_col]

theorem mem_outside : x ∈ s.outside ↔
    (s.i, x) ∉ A ∧ (s.N, x) ∉ A ∧ (s.T, x) ∉ A := by
  simp only [outside, mem_compl, ← mem_row, s.row_i, s.row_N, s.row_T,
    mem_union, mem_insert, mem_singleton, not_or]
  tauto

theorem card_links (hq : 7 ≤ q) (hf : Free A) : s.links.card = k q - 1 := by
  have htp : (s.T, s.p) ∈ A := mem_row.mp (by rw [s.row_T]; simp)
  have htq : (s.T, s.q') ∈ A := mem_row.mp (by rw [s.row_T]; simp)
  have hcap : col A s.p ∩ col A s.q' = {s.T} := by
    ext l
    rw [mem_inter, mem_col, mem_col, mem_singleton]
    exact ⟨fun h => hf.row_eq s.points.2.2 h.1 h.2 htp htq, fun h => h ▸ ⟨htp, htq⟩⟩
  let U := col A s.p ∪ col A s.q'
  have hsub : ({s.i, s.N, s.T} : Finset _) ⊆ U := by
    simp only [insert_subset_iff, singleton_subset_iff, U, mem_union, mem_col]
    exact ⟨.inl (mem_row.mp (by rw [s.row_i]; simp)),
      .inr (mem_row.mp (by rw [s.row_N]; simp)), .inl htp⟩
  have he : s.links = U \ {s.i, s.N, s.T} := by
    ext
    simp only [links, old, U, mem_inter, mem_compl, mem_sdiff, and_comm]
  have hu := card_union_add_card_inter (col A s.p) (col A s.q')
  rw [hcap, card_singleton] at hu
  have hd := card_sdiff_add_card_eq_card hsub
  rw [← he, card_insert_of_notMem (by simp [s.lines.1, s.lines.2.1]),
    card_pair s.lines.2.2] at hd
  have hp := s.v_p
  have hz := s.v_q'
  have ht := s.total
  have hk : 8 ≤ k q := Nat.succ_le_succ hq
  unfold v colDeg at hp hz
  unfold U at hd
  omega

/-- The two possible traces on the union of the three removed lines. -/
theorem link_trace (hf : Free A) (hl : l ∈ s.links) :
    (∃ c ∈ s.C', row A l \ s.outside = {s.p, c}) ∨
    (∃ a ∈ s.A', row A l \ s.outside = {s.q', a}) := by
  obtain ⟨ho, hp | hz⟩ := s.mem_links.mp hl
  · obtain ⟨hi, hn, ht⟩ := s.mem_old.mp ho
    obtain ⟨c, hc, hlc⟩ := s.through_p.1 l hp hi ht
    have hip : (s.i, s.p) ∈ A := mem_row.mp (by rw [s.row_i]; simp)
    have htp : (s.T, s.p) ∈ A := mem_row.mp (by rw [s.row_T]; simp)
    have hnc : (s.N, c) ∈ A := mem_row.mp (by rw [s.row_N]; simp [hc])
    refine .inl ⟨c, hc, ?_⟩
    ext x
    rw [mem_sdiff, mem_row, s.mem_outside, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, hm⟩
      by_cases h : x = s.p
      · exact .inl h
      right
      by_contra h'
      exact hm ⟨fun hy => h (hf.col_eq hi hx hy hp hip),
        fun hy => h' (hf.col_eq hn hx hy hlc hnc), fun hy => h (hf.col_eq ht hx hy hp htp)⟩
    · rintro (rfl | rfl)
      · exact ⟨hp, fun h => h.1 hip⟩
      · exact ⟨hlc, fun h => h.2.1 hnc⟩
  · obtain ⟨hi, hn, ht⟩ := s.mem_old.mp ho
    obtain ⟨a, ha, hla⟩ := s.through_q'.1 l hz hn ht
    have hnz : (s.N, s.q') ∈ A := mem_row.mp (by rw [s.row_N]; simp)
    have htz : (s.T, s.q') ∈ A := mem_row.mp (by rw [s.row_T]; simp)
    have hia : (s.i, a) ∈ A := mem_row.mp (by rw [s.row_i]; simp [ha])
    refine .inr ⟨a, ha, ?_⟩
    ext x
    rw [mem_sdiff, mem_row, s.mem_outside, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, hm⟩
      by_cases h : x = s.q'
      · exact .inl h
      right
      by_contra h'
      exact hm ⟨fun hy => h' (hf.col_eq hi hx hy hla hia),
        fun hy => h (hf.col_eq hn hx hy hz hnz), fun hy => h (hf.col_eq ht hx hy hz htz)⟩
    · rintro (rfl | rfl)
      · exact ⟨hz, fun h => h.2.1 hnz⟩
      · exact ⟨hla, fun h => h.1 hia⟩

end Grid.SplitData
