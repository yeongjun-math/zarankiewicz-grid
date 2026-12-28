module

public import Grid.Restore.Basic

/-! Direct 16 I §4. Reuse the labels i and T for the replacement lines,
and p for the merged point d. The remaining labels omit N and q' respectively. -/

@[expose] public section

namespace Grid.SplitData

open Finset

variable {q : ℕ} {A : Board (n q)} (s : SplitData q A)
variable {l x y : Fin (n q)}

abbrev Line := {l : Fin (n q) // l ≠ s.N}
abbrev Point := {x : Fin (n q) // x ≠ s.q'}

private theorem card_drop (a : Fin (n q)) :
    Fintype.card {b : Fin (n q) // b ≠ a} = Grid.N q := by
  rw [Fintype.card_subtype_compl (fun b => b = a), Fintype.card_fin,
    Fintype.card_unique, n, Nat.add_sub_cancel]

theorem card_line : Fintype.card s.Line = Grid.N q := card_drop _
theorem card_point : Fintype.card s.Point = Grid.N q := card_drop _

def collapse (x : Fin (n q)) : Fin (n q) := if x = s.q' then s.p else x

def first : Finset (Fin (n q)) := insert s.r (s.A' ∪ s.C')
def second : Finset (Fin (n q)) := {s.r, s.p} ∪ s.Z'

/-- New rows in the original point labels. Only lines different from N are used. -/
def newRow (l : Fin (n q)) : Finset (Fin (n q)) :=
  if l = s.i then s.first else if l = s.T then s.second else (row A l).image s.collapse

def merged : Inc s.Line s.Point :=
  univ.filter fun z => z.2.val ∈ s.newRow z.1.val

theorem mem_merged {m : s.Line} {z : s.Point} :
    (m, z) ∈ s.merged ↔ z.val ∈ s.newRow m.val := by
  simp only [merged, mem_filter, mem_univ, true_and]

theorem newRow_i : s.newRow s.i = s.first := ite_eq_left rfl

theorem newRow_T : s.newRow s.T = s.second := by
  rw [newRow, ite_eq_right s.lines.2.1.symm, ite_eq_left rfl]

theorem newRow_old (hl : l ∈ s.old) : s.newRow l = (row A l).image s.collapse := by
  obtain ⟨hi, _, ht⟩ := s.mem_old.mp hl
  rw [newRow, ite_eq_right hi, ite_eq_right ht]

theorem off_parts (hx : x ∈ ({s.r, s.p, s.q'} : Finset _)) :
    x ∉ s.A' ∧ x ∉ s.C' ∧ x ∉ s.Z' := by
  have h := disjoint_left.mp s.separate hx
  simp only [mem_union, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem collapse_eq (h : s.collapse x = s.collapse y) :
    x = y ∨ (x = s.p ∧ y = s.q') ∨ (x = s.q' ∧ y = s.p) := by
  unfold collapse at h
  split at h <;> split at h <;> grind

private theorem omitted (l : Fin (n q)) : s.q' ∉ s.newRow l := by
  obtain ⟨ha, hc, hz⟩ := s.off_parts (x := s.q') (by simp)
  unfold newRow
  split
  · simp [first, s.points.2.1.symm, ha, hc]
  split
  · simp [second, s.points.2.1.symm, s.points.2.2.symm, hz]
  intro h
  obtain ⟨x, _, hx⟩ := mem_image.mp h
  unfold collapse at hx
  split at hx
  · exact s.points.2.2 hx
  · contradiction

private theorem card_first (hq : 7 ≤ q) : s.first.card = k q := by
  obtain ⟨ha, hc, _⟩ := s.off_parts (x := s.r) (by simp)
  rw [first, card_insert_of_notMem (by simp [ha, hc]), card_union_of_disjoint s.parts.1,
    s.size_A, s.size_C]
  have := s.total
  have hk : 8 ≤ k q := Nat.succ_le_succ hq
  omega

private theorem card_second (hq : 7 ≤ q) : s.second.card = k q := by
  have hd : Disjoint ({s.r, s.p} : Finset _) s.Z' :=
    disjoint_left.mpr fun _ hx hz => disjoint_left.mp s.separate
      (by simp only [mem_insert, mem_singleton] at hx ⊢; tauto) (mem_union_right _ hz)
  rw [second, card_union_of_disjoint hd, card_pair s.points.1, s.size_Z]
  have hk : 8 ≤ k q := Nat.succ_le_succ hq
  omega

/-- A retained line never contains both p and q', since T already contains them. -/
private theorem inj_old (hf : Free A) (hl : l ∈ s.old) :
    Set.InjOn s.collapse (row A l) := by
  have h : s.p ∈ row A l → s.q' ∈ row A l → False := fun hp hz =>
    (s.mem_old.mp hl).2.2 (hf.row_eq s.points.2.2 (mem_row.mp hp) (mem_row.mp hz)
      (mem_row.mp (by rw [s.row_T]; simp)) (mem_row.mp (by rw [s.row_T]; simp)))
  intro x hx y hy he
  rcases s.collapse_eq he with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hxy
  · exact (h hx hy).elim
  · exact (h hy hx).elim

theorem rowDeg_merged (hq : 7 ≤ q) (hf : Free A) (m : s.Line) :
    rowDeg s.merged m = k q := by
  have he : (row s.merged m).card = (s.newRow m.val).card := by
    apply card_bij (fun x _ => x.val)
    · exact fun _ hx => s.mem_merged.mp (mem_row.mp hx)
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro x hx
      have hn : x ≠ s.q' := fun h => s.omitted _ (h ▸ hx)
      exact ⟨⟨x, hn⟩, mem_row.mpr (s.mem_merged.mpr hx), rfl⟩
  rw [rowDeg, he]
  by_cases hi : m.val = s.i
  · rw [hi, s.newRow_i, s.card_first hq]
  by_cases ht : m.val = s.T
  · rw [ht, s.newRow_T, s.card_second hq]
  have hl := s.mem_old.mpr ⟨hi, m.property, ht⟩
  rw [s.newRow_old hl, card_image_of_injOn (s.inj_old hf hl)]
  exact u_eq_zero_iff.mp (s.u_other _ hi m.property)

end Grid.SplitData
