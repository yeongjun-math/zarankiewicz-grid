module

public import Grid.Classes.Disjoint
public import Grid.Local.Defect

/-! Degree data for subsequent work. All formulas use the *given* coordinate
system of the n-board, even when its witness is transposed. In particular a
long object has signed deficit −1. -/

public section
namespace Grid.Classes
open Finset Sum Long

variable {q a : ℕ} {A : Board (n q)}

/-- The k−3 deleted cells are forced. Their two marginal counts are the deficits. -/
theorem RegularType.degrees (h : RegularType q A) (hq : 7 ≤ q) :
    e (Z A) = k q - 3 ∧ Completes (k q) A (A ∪ Z A) ∧
    (∀ i, u q A i = (rowDeg (Z A) i : ℤ)) ∧ (∀ p, v q A p = (colDeg (Z A) p : ℤ)) := by
  obtain ⟨he,B,hc⟩ := (RegularType.iff_completion hq).mp h
  have hd := (boundary_defect hq).mpr he
  have hz := hc.sdiff_eq_Z (by omega) hd (by omega)
  have hB := (Forced hq hd (by omega) hc).1
  have hs : B \ A ⊆ B := sdiff_subset
  obtain ⟨hr,hp⟩ := deletion_degrees hc.2.2 hs
  rw [Finset.sdiff_sdiff_eq_self hc.1,hz] at hr hp
  refine ⟨by rw [← hz]; exact hc.card_sdiff hd, hB ▸ hc,?_,?_⟩
  · intro i
    have := hr i
    unfold u
    omega
  · intro p
    have := hp p
    unfold v
    omega

/-- Dualize the frame and its two subsets if necessary. The plane, the plan,
and every cell are then in the forward orientation. -/
theorem LongType.coordinates (h : LongType q A) :
    ∃ C x y U V, ∃ f g : SplitAxis q ≃ Fin (n q), Frame q C x y ∧
      (Same x y U V ∨ Cross C x y U V) ∧ reindex f g (splitFan C x y U V) = A := by
  obtain ⟨C,x,y,U,V,fr,hp,f,g,he | he⟩ := h
  · exact ⟨C,x,y,U,V,f,g,fr,hp,he.symm⟩
  · refine ⟨transpose C,y,x,V,U,g,f,fr.dual,?_,?_⟩
    · rcases hp with ⟨i,hi,hj⟩ | ⟨i,j,hn,hu,hv,hi,hj,hg⟩
      · exact .inl ⟨i,hj,hi⟩
      · exact .inr ⟨j,i,hn.symm,hv,hu,hj,hi,fun p hp a ha => mt mem_transpose.mp (hg a ha p hp)⟩
    · rw [he,transpose_reindex,splitFan,splitFan,transpose_fan]

/-- U is on the row side and controls the columns x_h. V is on the column
side and controls the rows D_h. Both formulas include the extra slot none. -/
theorem LongType.degrees (h : LongType q A) :
    ∃ C x y U V, ∃ f g : SplitAxis q ≃ Fin (n q), Frame q C x y ∧
      (Same x y U V ∨ Cross C x y U V) ∧ reindex f g (splitFan C x y U V) = A ∧
      u q A (f (inr none)) = -1 ∧ v q A (g (inr none)) = -1 ∧
      (∀ r, u q A (f (inl r)) = 0) ∧ (∀ p, v q A (g (inl p)) = 0) ∧
      (∀ i, u q A (f (inr (some i))) = (q : ℤ) - 1 - (fiber (piece y V) i).card) ∧
      (∀ i, v q A (g (inr (some i))) = (q : ℤ) - 1 - (fiber (piece x U) i).card) := by
  obtain ⟨C,x,y,U,V,f,g,fr,hp,he⟩ := h.coordinates
  obtain ⟨hl,ht,hr,hc,hd,hx⟩ := fr.split_degrees U V
  refine ⟨C,x,y,U,V,f,g,fr,hp,he,?_⟩
  rw [← he]
  simp only [u,v,rowDeg_reindex,colDeg_reindex,hl,ht,hr,hc,hd,hx,k]
  refine ⟨by omega,by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega,
    fun _ => by omega⟩

/-- The dual edit has the same parameter, since the selected pencil has size a. -/
theorem ModifiedAt.coordinates (h : ModifiedAt q A a) :
    ∃ (d : Edit q) (f g : Option (Old q) ≃ Fin (n q)), d.Valid ∧ d.U.card = a ∧
      reindex f g d.board = A := by
  obtain ⟨d,hv,ha,f,g,he | he⟩ := h
  · exact ⟨d,f,g,hv,ha,he.symm⟩
  · refine ⟨d.dual,g,f,?_,d.card_pencil.trans ha,?_⟩
    · change 1 ≤ d.M.card ∧ d.M.card ≤ q - 1
      rw [d.card_pencil]
      exact hv
    · rw [he,transpose_reindex,d.transpose_board]

/-- The two possibly deficient pairs, their incidence pattern and signed deficits.
At an endpoint one of the two displayed parts is zero. -/
theorem ModifiedAt.degrees (h : ModifiedAt q A a) :
    ∃ L I B p, L ≠ I ∧ B ≠ p ∧ (L,B) ∉ A ∧ (I,p) ∉ A ∧ (L,p) ∈ A ∧ (I,B) ∈ A ∧
      u q A L = (a : ℤ) - 1 ∧ v q A B = (a : ℤ) - 1 ∧
      u q A I = (q : ℤ) - a - 1 ∧ v q A p = (q : ℤ) - a - 1 ∧
      (∀ i, i ≠ L → i ≠ I → u q A i = 0) ∧ (∀ x, x ≠ B → x ≠ p → v q A x = 0) := by
  obtain ⟨d,f,g,hv,rfl,rfl⟩ := h.coordinates
  refine ⟨f (some d.L),f none,g (some d.B),g none,by simp,by simp,by simp [Edit.Cell,d.off],
    by simp [Edit.Cell],by simp [Edit.Cell],by simp [Edit.Cell],?_⟩
  have h₁ := d.old_line
  have h₂ := d.old_point
  obtain ⟨hl,hu⟩ := hv
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [u,rowDeg_reindex]; omega
  · rw [v,colDeg_reindex]; omega
  · rw [u,rowDeg_reindex,d.new_row,k]; omega
  · rw [v,colDeg_reindex,d.new_col_degree,k]; omega
  · intro i
    obtain ⟨_ | l,rfl⟩ := f.surjective i
    · simp
    · simp only [f.injective.ne_iff,Option.some.injEq,ne_eq]
      intro hn _
      rw [u_eq_zero_iff,rowDeg_reindex,d.other_row l hn]
  · intro x
    obtain ⟨_ | r,rfl⟩ := g.surjective x
    · simp
    · simp only [g.injective.ne_iff,Option.some.injEq,ne_eq]
      intro hn _
      rw [v_eq_zero_iff,colDeg_reindex,d.other_col r hn]

private theorem card_support (hq : 7 ≤ q) (hl : 1 ≤ a) (hu : a ≤ q - 1)
    (w : Fin (n q) → ℤ) {l i : Fin (n q)} (hn : l ≠ i)
    (h₁ : w l = (a : ℤ) - 1) (h₂ : w i = (q : ℤ) - a - 1)
    (ho : ∀ j, j ≠ l → j ≠ i → w j = 0) :
    (univ.filter fun j => 0 < w j).card = if a = 1 ∨ a = q - 1 then 1 else 2 := by
  have eq : (univ.filter fun j => 0 < w j) = ({l,i} : Finset _).filter (fun j => 0 < w j) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    exact ⟨fun h => ⟨by by_contra! he; rw [ho j he.1 he.2] at h; omega,h⟩,And.right⟩
  rw [eq,filter_insert,filter_singleton]
  by_cases e : a = 1
  · simp [e,show ¬ 0 < w l by omega, show 0 < w i by omega]
  by_cases f : a = q - 1
  · simp [f,show 0 < w l by omega, show ¬ 0 < w i by omega]
  simp [e,f,show 0 < w l by omega,show 0 < w i by omega,card_pair hn]

/-- Drop exactly the zero parts in the two deficit lists. -/
theorem ModifiedAt.support (h : ModifiedAt q A a) (hq : 7 ≤ q) :
    R q A = (if a = 1 ∨ a = q - 1 then 1 else 2) ∧
    S q A = (if a = 1 ∨ a = q - 1 then 1 else 2) := by
  obtain ⟨L,I,B,p,hn,hm,_,_,_,_,hL,hB,hI,hp,hi,hx⟩ := h.degrees
  obtain ⟨d,hv,rfl,_⟩ := h
  exact ⟨card_support hq hv.1 hv.2 (u q A) hn hL hI hi,
    card_support hq hv.1 hv.2 (v q A) hm hB hp hx⟩

end Grid.Classes
