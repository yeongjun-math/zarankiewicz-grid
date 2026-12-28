module

public import Grid.Restore.Merge

/-! Compare column degrees by separating the retained lines from the three
special labels. In the new board N is unused and only i and T contribute. -/

public section

namespace Grid.SplitData

open Finset

variable {q : ℕ} {A : Board (n q)} (s : SplitData q A)

private theorem split_card (U : Finset (Fin (n q))) :
    U.card = (s.old ∩ U).card + ((if s.i ∈ U then 1 else 0) +
      ((if s.N ∈ U then 1 else 0) + (if s.T ∈ U then 1 else 0))) := by
  have he : U \ {s.i, s.N, s.T} = s.old ∩ U := by
    ext
    simp only [old, mem_inter, mem_sdiff, mem_compl, and_comm]
  rw [← card_sdiff_add_card_inter U {s.i, s.N, s.T}, he,
    inter_comm U]
  congr 1
  rw [← filter_mem_eq_inter, card_filter,
    sum_insert (by simp [s.lines.1, s.lines.2.1]),
    sum_insert (by simp [s.lines.2.2]), sum_singleton]

private theorem col_count (z : s.Point) :
    colDeg s.merged z = (s.old.filter fun l => z.val ∈ s.newRow l).card +
      ((if z.val ∈ s.first then 1 else 0) + (if z.val ∈ s.second then 1 else 0)) := by
  let U := univ.filter fun l => l ≠ s.N ∧ z.val ∈ s.newRow l
  have he : colDeg s.merged z = U.card := by
    unfold colDeg
    apply card_bij (fun l _ => l.val)
    · exact fun l hl => mem_filter.mpr ⟨mem_univ _, l.property, s.mem_merged.mp (mem_col.mp hl)⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro l hl
      obtain ⟨_, hn, hz⟩ := mem_filter.mp hl
      exact ⟨⟨l, hn⟩, mem_col.mpr (s.mem_merged.mpr hz), rfl⟩
  have ho : s.old ∩ U = s.old.filter fun l => z.val ∈ s.newRow l := by
    ext l
    simp only [U, mem_inter, mem_filter, mem_univ, true_and, s.mem_old]
    tauto
  rw [he, s.split_card U, ho]
  simp only [U, mem_filter, mem_univ, true_and, s.lines.1, s.lines.2.2.symm,
    ne_eq, not_false_eq_true, not_true_eq_false, false_and, s.newRow_i, s.newRow_T,
    ite_false, zero_add]

/-- Exactly the connecting lines and the new T pass through the merged point. -/
theorem colDeg_d (hq : 7 ≤ q) (hf : Free A) :
    colDeg s.merged ⟨s.p, s.points.2.2⟩ = k q := by
  have he : (s.old.filter fun l => s.p ∈ s.newRow l) = s.links := by
    ext l
    rw [mem_filter, s.mem_links]
    refine and_congr_right fun hl => ?_
    rw [s.newRow_old hl, mem_image]
    constructor
    · rintro ⟨x, hx, he⟩
      unfold collapse at he
      split at he
      · rename_i h
        exact .inr (h ▸ mem_row.mp hx)
      · exact .inl (he ▸ mem_row.mp hx)
    · rintro (hp | hz)
      · exact ⟨s.p, mem_row.mpr hp, by simp [collapse]⟩
      · exact ⟨s.q', mem_row.mpr hz, by simp [collapse]⟩
  obtain ⟨ha, hc, _⟩ := s.off_parts (x := s.p) (by simp)
  rw [s.col_count]
  simp [he, s.card_links hq hf, first, second, s.points.1.symm, ha, hc, k]

/-- At r two removed lines are replaced by two. At each point of A', C', Z'
one is replaced by one. Outside points have no incidence on either side. -/
theorem colDeg_other (z : s.Point) (hp : z.val ≠ s.p) :
    colDeg s.merged z = colDeg A z.val := by
  have he : (s.old.filter fun l => z.val ∈ s.newRow l) = s.old ∩ col A z.val := by
    ext l
    rw [mem_filter, mem_inter, mem_col]
    refine and_congr_right fun hl => ?_
    rw [s.newRow_old hl, mem_image]
    constructor
    · rintro ⟨x, hx, he⟩
      unfold collapse at he
      split at he
      · exact (hp he.symm).elim
      · exact he ▸ mem_row.mp hx
    · exact fun h => ⟨z.val, mem_row.mpr h, by simp [collapse, z.property]⟩
  rw [s.col_count, he, colDeg, s.split_card (col A z.val)]
  congr 1
  simp only [mem_col, ← mem_row, s.row_i, s.row_N, s.row_T, first, second,
    mem_union, mem_insert, mem_singleton, hp, z.property, or_false, false_or]
  by_cases hr : z.val = s.r
  · have hz := (s.off_parts (x := s.r) (by simp)).2.2
    simp [hr, hz]
  by_cases ha : z.val ∈ s.A'
  · have hc := disjoint_left.mp s.parts.1 ha
    simp [hr, ha, hc]
  simp [hr, ha]

theorem regular_merged (hq : 7 ≤ q) (hf : Free A) : Regular (k q) s.merged := by
  refine ⟨s.rowDeg_merged hq hf, fun z => ?_⟩
  by_cases he : z.val = s.p
  · rw [show z = ⟨s.p, s.points.2.2⟩ from Subtype.ext he]
    exact s.colDeg_d hq hf
  rw [s.colDeg_other z he]
  exact v_eq_zero_iff.mp (s.v_other z.val he z.property)

end Grid.SplitData
