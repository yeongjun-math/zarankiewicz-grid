module

public import Grid.Core.Basic

/-! Adjoin one row and one column to a board. Index 0 is new on both axes. -/

public section

namespace Grid

variable {m : ℕ} (A : Board m) (i p : Fin m)

/-- Keep all old marks with both indices shifted by one and add exactly
the three cells opposite the old pair `(i,p)` in the enlarged board. -/
@[expose] def threeCells : Board (m + 1) :=
  insert (0, 0) (insert (0, p.succ) (insert (i.succ, 0)
    (A.map ((Fin.succEmb m).prodMap (Fin.succEmb m)))))

private theorem zero_ne_succ (a : Fin m) : (0 : Fin (m + 1)) ≠ a.succ :=
  (Fin.succ_ne_zero a).symm

@[simp] theorem mem_threeCells_old (j r : Fin m) :
    (j.succ, r.succ) ∈ threeCells A i p ↔ (j, r) ∈ A := by
  simp [threeCells, Finset.mem_map, Prod.exists]

@[simp] theorem mem_threeCells_new_row (r : Fin m) :
    (0, r.succ) ∈ threeCells A i p ↔ r = p := by
  simp [threeCells, Finset.mem_map, Prod.exists, zero_ne_succ]

@[simp] theorem mem_threeCells_new_col (j : Fin m) :
    (j.succ, 0) ∈ threeCells A i p ↔ j = i := by
  simp [threeCells, Finset.mem_map, Prod.exists, zero_ne_succ]

@[simp] theorem mem_threeCells_corner : (0, 0) ∈ threeCells A i p :=
  Finset.mem_insert_self _ _

theorem e_threeCells : e (threeCells A i p) = e A + 3 := by
  unfold e threeCells
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_map]
  all_goals simp [Finset.mem_map, Prod.exists, zero_ne_succ]

private theorem zero_notMem_shift (s : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ s.map (Fin.succEmb m) := by
  rintro h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero j hj

private theorem card_with_zero {s : Finset (Fin m)} {t : Finset (Fin (m + 1))}
    (h0 : 0 ∈ t) (hs : ∀ j : Fin m, j.succ ∈ t ↔ j ∈ s) :
    t.card = s.card + 1 := by
  have h : t = insert 0 (s.map (Fin.succEmb m)) := by
    apply Finset.ext
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [h0]
    · rw [Finset.mem_insert, or_iff_right (Fin.succ_ne_zero j), hs]
      exact (Finset.mem_map' (Fin.succEmb m)).symm
  rw [h, Finset.card_insert_of_notMem (zero_notMem_shift _), Finset.card_map]

theorem rowDeg_threeCells :
    rowDeg (threeCells A i p) i.succ = rowDeg A i + 1 := by
  apply card_with_zero <;> simp [row]

theorem colDeg_threeCells :
    colDeg (threeCells A i p) p.succ = colDeg A p + 1 := by
  apply card_with_zero <;> simp [col]

/-- Two old rows cannot both use the fresh column. The fresh row meets
row `i` only at 0 and any other old row only possibly at `p.succ`. -/
theorem free_threeCells (hf : Free A) (hip : (i, p) ∉ A) : Free (threeCells A i p) := by
  have hnew (j : Fin m) :
      (row (threeCells A i p) 0 ∩ row (threeCells A i p) j.succ).card ≤ 1 := by
    apply Finset.card_le_one_iff_subset_singleton.mpr
    refine ⟨if j = i then 0 else p.succ, ?_⟩
    intro x
    refine Fin.cases ?_ (fun r => ?_) x
    · intro hx
      have hji : j = i := by simpa [row] using hx
      simp [hji]
    · intro hx
      obtain ⟨hr, hjr⟩ : r = p ∧ (j, r) ∈ A := by simpa [row] using hx
      subst r
      have hji : j ≠ i := fun h => hip (h ▸ hjr)
      simp [hji]
  have hold (j l : Fin m) (hjl : j ≠ l) :
      (row (threeCells A i p) j.succ ∩ row (threeCells A i p) l.succ).card ≤ 1 := by
    apply Nat.le_trans _ (hf j l hjl)
    rw [← Finset.card_map (Fin.succEmb m) (s := row A j ∩ row A l)]
    apply Finset.card_le_card
    intro x
    refine Fin.cases ?_ (fun r => ?_) x
    · intro hx
      obtain ⟨hj, hl⟩ : j = i ∧ l = i := by simpa [row] using hx
      exact (hjl (hj.trans hl.symm)).elim
    · change _ → Fin.succEmb m r ∈ _
      rw [Finset.mem_map']
      simp [row]
  intro j l
  refine Fin.cases ?_ (fun a => ?_) j <;> refine Fin.cases ?_ (fun b => ?_) l
  · exact fun h => (h rfl).elim
  · exact fun _ => hnew b
  · rw [Finset.inter_comm]
    exact fun _ => hnew a
  · exact fun h => hold a b (fun e => h (congrArg Fin.succ e))

end Grid
