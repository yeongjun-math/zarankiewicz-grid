module

public import Grid.Restore.Cover
public import Grid.Restore.Merge

/-! Lines in opposite pencils are disjoint before identification and meet
precisely at d afterwards. This is where the exact cover is needed. -/

public section

namespace Grid.SplitData

open Finset

variable {q : ℕ} {A : Board (n q)} (s : SplitData q A)
variable {l m : Fin (n q)}

theorem cross_disjoint (hq : 7 ≤ q) (hf : Free A) (hl : l ∈ s.old) (hm : m ∈ s.old)
    (hp : (l, s.p) ∈ A) (hz : (m, s.q') ∈ A) : Disjoint (row A l) (row A m) := by
  obtain ⟨hli, _, hlt⟩ := s.mem_old.mp hl
  obtain ⟨_, hmn, hmt⟩ := s.mem_old.mp hm
  have htp : (s.T, s.p) ∈ A := mem_row.mp (by rw [s.row_T]; simp)
  have htz : (s.T, s.q') ∈ A := mem_row.mp (by rw [s.row_T]; simp)
  apply disjoint_left.mpr
  intro x hxl hxm
  have hx := mem_row.mp hxl
  have hy := mem_row.mp hxm
  have hxt : (s.T, x) ∉ A := fun ht => s.points.2.2
    ((hf.col_eq hlt hp htp hx ht).trans (hf.col_eq hmt hy ht hz htz))
  have hxi : (s.i, x) ∉ A := by
    intro hi
    have he := hf.col_eq hli hx hi hp (mem_row.mp (by rw [s.row_i]; simp))
    exact hxt (he.symm ▸ htp)
  have hxn : (s.N, x) ∉ A := by
    intro hn
    have he := hf.col_eq hmn hy hn hz (mem_row.mp (by rw [s.row_N]; simp))
    exact hxt (he.symm ▸ htz)
  have hw := s.mem_outside.mpr ⟨hxi, hxn, hxt⟩
  have he : l = m := (s.exact_cover hq hf hw).unique
    ⟨s.mem_links.mpr ⟨hl, .inl hp⟩, hx⟩ ⟨s.mem_links.mpr ⟨hm, .inr hz⟩, hy⟩
  exact hlt (hf.row_eq s.points.2.2 hp (he.symm ▸ hz) htp htz)

theorem cross_inter (hq : 7 ≤ q) (hf : Free A) (hl : l ∈ s.old) (hm : m ∈ s.old)
    (hp : (l, s.p) ∈ A) (hz : (m, s.q') ∈ A) :
    s.newRow l ∩ s.newRow m = {s.p} := by
  have hd := s.cross_disjoint hq hf hl hm hp hz
  rw [s.newRow_old hl, s.newRow_old hm]
  ext x
  rw [mem_inter, mem_image, mem_image, mem_singleton]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, z, hz', he⟩
    rcases s.collapse_eq he with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (disjoint_left.mp hd hy hz').elim
    · simp [collapse]
    · simp [collapse]
  · rintro rfl
    exact ⟨⟨s.p, mem_row.mpr hp, by simp [collapse]⟩,
      s.q', mem_row.mpr hz, by simp [collapse]⟩

/-- Outside the cross case every common point lifts to an old common point. -/
theorem old_inter_le (hq : 7 ≤ q) (hf : Free A) (hl : l ∈ s.old) (hm : m ∈ s.old)
    (hne : l ≠ m) : (s.newRow l ∩ s.newRow m).card ≤ 1 := by
  by_cases hp : (l, s.p) ∈ A ∧ (m, s.q') ∈ A
  · rw [s.cross_inter hq hf hl hm hp.1 hp.2, card_singleton]
  by_cases hz : (m, s.p) ∈ A ∧ (l, s.q') ∈ A
  · rw [inter_comm, s.cross_inter hq hf hm hl hz.1 hz.2, card_singleton]
  have hs : s.newRow l ∩ s.newRow m ⊆ (row A l ∩ row A m).image s.collapse := by
    rw [s.newRow_old hl, s.newRow_old hm]
    intro x hx
    rw [mem_inter, mem_image, mem_image] at hx
    obtain ⟨⟨y, hy, rfl⟩, z, hz', he⟩ := hx
    rcases s.collapse_eq he with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_image_of_mem _ (mem_inter.mpr ⟨hy, hz'⟩)
    · exact (hz ⟨mem_row.mp hz', mem_row.mp hy⟩).elim
    · exact (hp ⟨mem_row.mp hy, mem_row.mp hz'⟩).elim
  exact (card_le_card hs).trans (card_image_le.trans (hf l m hne))

end Grid.SplitData
