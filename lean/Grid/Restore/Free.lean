module

public import Grid.Restore.Links

/-! The replacement lines meet one another in r. Each meets a retained
line at most once, by the old rectangle bound and the two NoJoin families. -/

public section

namespace Grid.SplitData

open Finset

variable {q : ℕ} {A : Board (n q)} (s : SplitData q A)
variable {l m x : Fin (n q)}

theorem first_inter_second : s.first ∩ s.second = {s.r} := by
  ext x
  rw [first, second, mem_inter, mem_insert, mem_union, mem_union, mem_insert,
    mem_singleton, mem_singleton]
  by_cases hr : x = s.r
  · simp [hr]
  simp only [hr, false_or, iff_false]
  rintro ⟨hac, rfl | hz⟩
  · obtain ⟨ha, hc, _⟩ := s.off_parts (x := s.p) (by simp)
    exact hac.elim ha hc
  · exact disjoint_left.mp (disjoint_union_left.mpr s.parts.2) (mem_union.mpr hac) hz

private theorem inter_image_le {U : Finset (Fin (n q))}
    (h : ∀ x y, (l, x) ∈ A → (l, y) ∈ A → s.collapse x ∈ U → s.collapse y ∈ U → x = y) :
    (U ∩ (row A l).image s.collapse).card ≤ 1 := by
  apply card_le_one_iff.mpr
  simp only [mem_inter, mem_image, mem_row]
  rintro _ _ ⟨hx, x, hxl, rfl⟩ ⟨hy, y, hyl, rfl⟩
  exact congrArg _ (h x y hxl hyl hx hy)

private theorem pre_first (h : s.collapse x ∈ s.first) :
    x = s.r ∨ x ∈ s.A' ∨ x ∈ s.C' := by
  obtain ⟨ha, hc, _⟩ := s.off_parts (x := s.p) (by simp)
  unfold collapse at h
  split at h
  · simp [first, s.points.1.symm, ha, hc] at h
  · simpa only [first, mem_insert, mem_union] using h

theorem first_inter_old (hf : Free A) (hl : l ∈ s.old) :
    (s.first ∩ s.newRow l).card ≤ 1 := by
  rw [s.newRow_old hl]
  apply s.inter_image_le
  intro x y hx hy hx' hy'
  obtain ⟨hi, hn, _⟩ := s.mem_old.mp hl
  have hi' (h : x = s.r ∨ x ∈ s.A') (h' : y = s.r ∨ y ∈ s.A') : x = y := by
    apply hf.col_eq hi hx _ hy _ <;> apply mem_row.mp <;>
      rw [s.row_i, mem_union, mem_insert] <;> tauto
  have hn' (h : x = s.r ∨ x ∈ s.C') (h' : y = s.r ∨ y ∈ s.C') : x = y := by
    apply hf.col_eq hn hx _ hy _ <;> apply mem_row.mp <;>
      rw [s.row_N, mem_union, mem_insert] <;> tauto
  rcases s.pre_first hx' with hr | ha | hc <;> rcases s.pre_first hy' with hr' | ha' | hc'
  · exact hi' (.inl hr) (.inl hr')
  · exact hi' (.inl hr) (.inr ha')
  · exact hn' (.inl hr) (.inr hc')
  · exact hi' (.inr ha) (.inl hr')
  · exact hi' (.inr ha) (.inr ha')
  · exact ((s.apart_AC x ha y hc').2 l hx hy).elim
  · exact hn' (.inr hc) (.inl hr')
  · exact ((s.apart_AC y ha' x hc).2 l hy hx).elim
  · exact hn' (.inr hc) (.inr hc')

private theorem pre_second (h : s.collapse x ∈ s.second) : x = s.r ∨ (s.T, x) ∈ A := by
  rw [← mem_row, s.row_T]
  by_cases he : x = s.q'
  · simp [he]
  simp only [collapse, ite_eq_right he, second, mem_union, mem_insert, mem_singleton] at h ⊢
  tauto

/-- A retained line containing r avoids T, including its two special points. -/
private theorem avoids_T (hf : Free A) (hl : l ∈ s.old) (hr : (l, s.r) ∈ A)
    (hx : (l, x) ∈ A) (ht : (s.T, x) ∈ A) : False := by
  obtain ⟨hi, hn, _⟩ := s.mem_old.mp hl
  rw [← mem_row, s.row_T, mem_union, mem_insert, mem_singleton] at ht
  rcases ht with (rfl | rfl) | hz
  · exact hi (hf.row_eq s.points.1 hr hx (mem_row.mp (by rw [s.row_i]; simp))
      (mem_row.mp (by rw [s.row_i]; simp)))
  · exact hn (hf.row_eq s.points.2.1 hr hx (mem_row.mp (by rw [s.row_N]; simp))
      (mem_row.mp (by rw [s.row_N]; simp)))
  · exact (s.apart_rZ x hz).2 l hr hx

theorem second_inter_old (hf : Free A) (hl : l ∈ s.old) :
    (s.second ∩ s.newRow l).card ≤ 1 := by
  rw [s.newRow_old hl]
  apply s.inter_image_le
  intro x y hx hy hx' hy'
  rcases s.pre_second hx' with rfl | hxt <;> rcases s.pre_second hy' with rfl | hyt
  · rfl
  · exact (s.avoids_T hf hl hx hy hyt).elim
  · exact (s.avoids_T hf hl hy hx hxt).elim
  · exact hf.col_eq (s.mem_old.mp hl).2.2 hx hxt hy hyt

private theorem inter_le (hq : 7 ≤ q) (hf : Free A) (hl : l ≠ s.N) (hm : m ≠ s.N)
    (hne : l ≠ m) : (s.newRow l ∩ s.newRow m).card ≤ 1 := by
  have cases_line {z} (hz : z ≠ s.N) : z = s.i ∨ z = s.T ∨ z ∈ s.old := by
    rw [s.mem_old]
    tauto
  rcases cases_line hl with rfl | rfl | hol <;> rcases cases_line hm with rfl | rfl | hom
  · exact (hne rfl).elim
  · rw [s.newRow_i, s.newRow_T, s.first_inter_second, card_singleton]
  · rw [s.newRow_i]
    exact s.first_inter_old hf hom
  · rw [inter_comm, s.newRow_i, s.newRow_T, s.first_inter_second, card_singleton]
  · exact (hne rfl).elim
  · rw [s.newRow_T]
    exact s.second_inter_old hf hom
  · rw [inter_comm, s.newRow_i]
    exact s.first_inter_old hf hol
  · rw [inter_comm, s.newRow_T]
    exact s.second_inter_old hf hol
  · exact s.old_inter_le hq hf hol hom hne

theorem free_merged (hq : 7 ≤ q) (hf : Free A) : Free s.merged := by
  intro l m hne
  have hc := s.inter_le hq hf l.property m.property (fun h => hne (Subtype.ext h))
  apply card_le_one_iff.mpr
  intro x y hx hy
  simp only [mem_inter, mem_row, s.mem_merged] at hx hy
  exact Subtype.ext (card_le_one_iff.mp hc (mem_inter.mpr hx) (mem_inter.mpr hy))

end Grid.SplitData
