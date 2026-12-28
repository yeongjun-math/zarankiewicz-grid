module

public import Grid.Classes.Disjoint
public import Grid.Restore.Results

/-! Direct 16 I §4 to Appendix B, with the labels of reviews/classmap.md.
S28 kept p as the merged point d. It becomes q' in the edited board, while
the new point becomes p. We first take the entire list C', of size t+1. -/

@[expose] public section
namespace Grid.Classes.Restoration
open Finset

variable {q : ℕ} {A : Board (n q)} (s : SplitData q A)

/-- The four old coordinates j,d,r,T' in the S28 plane. -/
abbrev line : s.Line := ⟨s.i,s.lines.1⟩
abbrev point : s.Point := ⟨s.p,s.points.2.2⟩
abbrev common : s.Point := ⟨s.r,s.points.2.1⟩
abbrev join : s.Line := ⟨s.T,s.lines.2.2.symm⟩

def chosen : Finset s.Point := univ.filter fun x => x.val ∈ s.C'
def moved : Finset s.Line := univ.filter fun l => l.val ∈ s.old ∧ (l.val,s.p) ∈ A

private theorem chosen_card : (chosen s).card = s.t + 1 := by
  rw [← s.size_C]
  apply card_bij (fun x _ => x.val)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro x hx
    have hn : x ≠ s.q' := fun e => (s.off_parts (x := s.q') (by simp)).2.1 (e ▸ hx)
    exact ⟨⟨x,hn⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

/-- On retained lines only q' is identified with p. -/
private theorem retained {l : s.Line} (hl : l.val ∈ s.old) (x : s.Point) :
    (l,x) ∈ s.merged ↔ (l.val,x.val) ∈ A ∨ (x.val = s.p ∧ (l.val,s.q') ∈ A) := by
  rw [s.mem_merged, s.newRow_old hl, mem_image]
  constructor
  · rintro ⟨z,hz,he⟩
    unfold SplitData.collapse at he
    split at he
    · rename_i h
      exact .inr ⟨he.symm,h ▸ mem_row.mp hz⟩
    · exact .inl (he ▸ mem_row.mp hz)
  · rintro (hx | ⟨e,hx⟩)
    · exact ⟨x.val,mem_row.mpr hx,by simp [SplitData.collapse,x.property]⟩
    · exact ⟨s.q',mem_row.mpr hx,by simp [SplitData.collapse,e]⟩

private theorem on_line (x : s.Point) :
    (line s,x) ∈ s.merged ↔ x.val = s.r ∨ x.val ∈ s.A' ∨ x.val ∈ s.C' := by
  simp [s.mem_merged,line,s.newRow_i,SplitData.first]

private theorem through_point (l : s.Line) (hl : l.val ∈ s.old) :
    (l,point s) ∈ s.merged ↔ (l.val,s.p) ∈ A ∨ (l.val,s.q') ∈ A := by
  rw [retained s hl]
  simp

private theorem off : (line s,point s) ∉ s.merged := by
  obtain ⟨ha,hc,_⟩ := s.off_parts (x := s.p) (by simp)
  simp [on_line,point,s.points.1.symm,ha,hc]

private theorem on_common : (line s,common s) ∈ s.merged :=
  (on_line s _).mpr (.inl rfl)

/-- A retained line through d is moved precisely when it meets j in C'.
This uses incidence witnesses, not just the counts of deficient objects. -/
private theorem trace (hq : 7 ≤ q) (hf : Free A) (l : s.Line) (x : s.Point)
    (hb : (l,point s) ∈ s.merged) (hx : (line s,x) ∈ s.merged) (hlx : (l,x) ∈ s.merged) :
    (l ∈ moved s ↔ x ∈ chosen s) := by
  have hn : l ≠ line s := fun e => off s (e ▸ hb)
  have hi : l.val ≠ s.i := fun e => hn (Subtype.ext e)
  by_cases ht : l.val = s.T
  · have hj : (l,common s) ∈ s.merged := by
      rw [s.mem_merged, ht, s.newRow_T]
      simp [SplitData.second]
    have he := (s.free_merged hq hf).col_eq hn hlx hx hj (on_common s)
    have hc := (s.off_parts (x := s.r) (by simp)).2.1
    simp [moved,chosen,s.mem_old,ht,he,common,hc]
  have ho := s.mem_old.mpr ⟨hi,l.property,ht⟩
  simp only [moved, chosen, mem_filter, mem_univ, true_and, ho]
  have recover (z) (h : z ∈ s.A' ∨ z ∈ s.C') (hz : (l.val,z) ∈ A) : x.val = z := by
    have nz : z ≠ s.q' := by
      rintro rfl
      obtain ⟨ha,hc,_⟩ := s.off_parts (x := s.q') (by simp)
      exact h.elim ha hc
    let w : s.Point := ⟨z,nz⟩
    have hw : (line s,w) ∈ s.merged := (on_line s w).mpr (.inr h)
    have hw' : (l,w) ∈ s.merged := (retained s ho w).mpr (.inl hz)
    exact congrArg Subtype.val ((s.free_merged hq hf).col_eq hn hlx hx hw' hw)
  constructor
  · intro hp
    obtain ⟨z,hz,hlz⟩ := s.through_p.1 _ hp hi ht
    rwa [recover z (.inr hz) hlz]
  · intro hc
    rcases (through_point s l ho).mp hb with hp | hp
    · exact hp
    obtain ⟨z,hz,hlz⟩ := s.through_q'.1 _ hp l.property ht
    exact (disjoint_left.mp s.parts.1 hz (recover z (.inl hz) hlz ▸ hc)).elim

variable (hq : 7 ≤ q) (hf : Free A) (f : s.Line ≃ Old q) (g : s.Point ≃ Old q)

/-- The actual marked plane and list. The numberings f and g are completely arbitrary. -/
def edit : Edit q where
  base := reindex f g s.merged
  plane := plane_reindex f g (s.regular_merged hq hf) (s.free_merged hq hf)
  L := f (line s)
  B := g (point s)
  c := g (common s)
  H := f (join s)
  U := (chosen s).map g.toEmbedding
  M := (moved s).map f.toEmbedding
  off := by rw [mem_reindex]; exact off s
  onL := by rw [mem_reindex]; exact on_common s
  onB := (mem_reindex _ _ _ _ _).mpr (by
    simp [s.mem_merged, join, point, s.newRow_T, SplitData.second])
  corner := (mem_reindex _ _ _ _ _).mpr (by
    simp [s.mem_merged, join, common, s.newRow_T, SplitData.second])
  subU := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact mem_row.mpr ((mem_reindex _ _ _ _ _).mpr
      ((on_line s x).mpr (.inr (.inr (mem_filter.mp hx).2))))
  subM := by
    intro r hr
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hr
    obtain ⟨ho,hp⟩ := (mem_filter.mp hl).2
    exact mem_col.mpr ((mem_reindex _ _ _ _ _).mpr ((through_point s l ho).mpr (.inl hp)))
  omitC := by
    have hc := (s.off_parts (x := s.r) (by simp)).2.1
    simpa only [mem_map_equiv, Equiv.symm_apply_apply, chosen, mem_filter, mem_univ,
      true_and, common] using hc
  omitH := by simp [moved,join,s.mem_old]
  trace := by
    intro r z
    obtain ⟨l,rfl⟩ := f.surjective r
    obtain ⟨x,rfl⟩ := g.surjective z
    simp only [mem_reindex,mem_map_equiv,Equiv.symm_apply_apply]
    exact trace s hq hf l x


/-- Give the new line the name N. All other line names are retained. -/
def rows : Option (Old q) ≃ Fin (n q) :=
  (Equiv.optionCongr f.symm).trans (Equiv.optionSubtypeNe s.N)

/-- S28's merged point has the temporary label p. Restore the old label q'
there, and reserve p for the new column. -/
def cols : Option (Old q) ≃ Fin (n q) :=
  ((Equiv.optionCongr g.symm).trans (Equiv.optionSubtypeNe s.q')).trans
    (Equiv.swap s.q' s.p)

private theorem swap_old (x : s.Point) :
    Equiv.swap s.q' s.p x.val = if x.val = s.p then s.q' else x.val := by
  by_cases h : x.val = s.p
  · rw [ite_eq_left h,h,Equiv.swap_apply_right]
  · rw [ite_eq_right h,Equiv.swap_apply_of_ne_of_ne x.property h]

private theorem i_mem (z) : (s.i,z) ∈ A ↔ z = s.r ∨ z = s.p ∨ z ∈ s.A' := by
  rw [← mem_row,s.row_i]
  simp only [mem_union,mem_insert,mem_singleton,or_assoc]

private theorem N_mem (z) : (s.N,z) ∈ A ↔ z = s.r ∨ z = s.q' ∨ z ∈ s.C' := by
  rw [← mem_row,s.row_N]
  simp only [mem_union,mem_insert,mem_singleton,or_assoc]

private theorem T_mem (z) : (s.T,z) ∈ A ↔ z = s.p ∨ z = s.q' ∨ z ∈ s.Z' := by
  rw [← mem_row,s.row_T]
  simp only [mem_union,mem_insert,mem_singleton,or_assoc]

include hf in
private theorem old_cells (l : s.Line) (x : s.Point) :
    ((l,x) ∈ s.merged ∧ ¬ (l.val = s.i ∧ x.val ∈ s.C') ∧
      ¬ ((l.val ∈ s.old ∧ (l.val,s.p) ∈ A) ∧ x.val = s.p) ∧
      ¬ (l.val = s.T ∧ x.val = s.r)) ↔ (l.val,Equiv.swap s.q' s.p x.val) ∈ A := by
  rw [swap_old]
  obtain ⟨hrp,hrq,hpq⟩ := s.points
  obtain ⟨hiN,hiT,hNT⟩ := s.lines
  obtain ⟨ha,hc,_⟩ := s.off_parts (x := s.p) (by simp)
  obtain ⟨ha',_,_⟩ := s.off_parts (x := s.q') (by simp)
  obtain ⟨_,hc',hz⟩ := s.off_parts (x := s.r) (by simp)
  by_cases hi : l.val = s.i
  · rw [s.mem_merged,hi,s.newRow_i]
    by_cases hp : x.val = s.p
    · simp [SplitData.first,hp,hrp.symm,hrq.symm,hpq.symm,ha,ha',hc,i_mem]
    simp only [SplitData.first,mem_insert,mem_union,s.mem_old,ite_eq_right hp,i_mem]
    have hac : x.val ∈ s.A' → x.val ∉ s.C' := fun hz => disjoint_left.mp s.parts.1 hz
    grind
  by_cases ht : l.val = s.T
  · rw [s.mem_merged,ht,s.newRow_T]
    by_cases hp : x.val = s.p
    · simp [SplitData.second,hp,hrp.symm,hiT.symm,s.mem_old,T_mem]
    simp only [SplitData.second,mem_union,mem_insert,mem_singleton,ite_eq_right hp,T_mem]
    have := x.property
    grind
  have ho := s.mem_old.mpr ⟨hi,l.property,ht⟩
  rw [retained s ho]
  by_cases hp : x.val = s.p
  · have avoid : (l.val,s.p) ∈ A → (l.val,s.q') ∉ A :=
      fun h h' => ht (hf.row_eq hpq h h' ((T_mem s _).mpr (.inl rfl))
        ((T_mem s _).mpr (.inr (.inl rfl))))
    simp only [hi,ht,hp,ho,ite_true]
    tauto
  simp [hp,hi,ht]

/-- The inverse construction is an equality of labeled boards, at a=t+1. -/
theorem reconstruct : reindex (rows s f) (cols s g) (edit s hq hf f g).board = A := by
  apply (reindex_eq_iff _ _ _ _).mpr
  rintro (_ | j) (_ | z)
  · have hc := (s.off_parts (x := s.p) (by simp)).2.1
    simp only [Edit.mem_board,Edit.Cell,rows,cols,Equiv.trans_apply,Equiv.optionCongr_apply,
      Option.map_none,Equiv.optionSubtypeNe_none,Equiv.swap_apply_left]
    simp [N_mem,s.points.1.symm,s.points.2.2,hc]
  · obtain ⟨x,rfl⟩ := g.surjective z
    simp only [Edit.mem_board, Edit.Cell, edit, g.injective.eq_iff, mem_map_equiv,
      Equiv.symm_apply_apply, chosen, mem_filter, mem_univ, true_and, Subtype.ext_iff,
      rows,cols,Equiv.trans_apply,Equiv.optionCongr_apply,Option.map_none,Option.map_some,
      Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,point,common,swap_old,N_mem]
    split
    · simp_all
    · have := x.property
      tauto
  · obtain ⟨l,rfl⟩ := f.surjective j
    simp only [Edit.mem_board, Edit.Cell, edit, f.injective.eq_iff, mem_map_equiv,
      Equiv.symm_apply_apply, moved, mem_filter, mem_univ, true_and, Subtype.ext_iff,
      rows,cols,Equiv.trans_apply,Equiv.optionCongr_apply,Option.map_none,Option.map_some,
      Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,Equiv.swap_apply_left,line,join]
    by_cases hi : l.val = s.i
    · simp [hi,i_mem]
    by_cases ht : l.val = s.T
    · simp [ht,T_mem]
    simp [hi,ht,s.mem_old,l.property]
  · obtain ⟨l,rfl⟩ := f.surjective j
    obtain ⟨x,rfl⟩ := g.surjective z
    simp only [Edit.mem_board, Edit.Cell, edit, f.injective.eq_iff, g.injective.eq_iff,
      mem_reindex, mem_map_equiv, Equiv.symm_apply_apply, moved,chosen,mem_filter,mem_univ,
      true_and,Subtype.ext_iff,rows,cols,Equiv.trans_apply,Equiv.optionCongr_apply,
      Option.map_some,Equiv.optionSubtypeNe_some,line,join,point,common]
    exact old_cells s hf l x

theorem parameter : (edit s hq hf f g).U.card = s.t + 1 :=
  (card_map _).trans (chosen_card s)

include hq hf in
theorem raw : ModifiedAt q A (s.t + 1) := by
  let f := Fintype.equivFinOfCardEq s.card_line
  let g := Fintype.equivFinOfCardEq s.card_point
  have e := parameter s hq hf f g
  refine ⟨edit s hq hf f g,?_,e,rows s f,cols s g,.inl (reconstruct s hq hf f g).symm⟩
  have ht := s.total
  rw [k] at ht
  rw [Edit.Valid,e]
  omega

include hq hf in
theorem raw_zero (hz : s.h = 0) : ModifiedAt q A (q - 1) := by
  have ht := s.total
  rw [k] at ht
  rw [show q - 1 = s.t + 1 by omega]
  exact raw s hq hf

end Grid.Classes.Restoration
