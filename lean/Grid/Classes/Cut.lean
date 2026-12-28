module

public import Grid.Classes.Pieces

/-! Cutting out a nonincident line and point, retaining bijections to the original
names. This works both for an arbitrary plane (k directions) and for a long pair
(k+1 slots). -/

public section
namespace Grid.Classes
open Finset Sum Long

variable {m q : ℕ} {A : Board m} {L T : Fin m}
  {X H : Type} [Fintype X] [Fintype H]

/-- Number the remaining objects, then the prescribed labeled objects and the pole. -/
private theorem enumerate (l : Fin m) (s : Finset (Fin m)) (hl : l ∉ s)
    (u : H ≃ ↥s) (hc : Fintype.card X + Fintype.card H + 1 = m) :
    ∃ f : Axis X H ≃ Fin m, f (inr none) = l ∧
      (∀ i, f (inr (some i)) = (u i).val) ∧ ∀ a, f (inl a) ∉ s := by
  let W := (insert l s)ᶜ
  have hs : s.card = Fintype.card H := by rw [Fintype.card_congr u,Fintype.card_coe]
  have hw : Fintype.card X = Fintype.card ↥W := by
    rw [Fintype.card_coe,show W = (insert l s)ᶜ from rfl,card_compl,
      Fintype.card_fin,card_insert_of_notMem hl,hs]
    omega
  let v := Fintype.equivOfCardEq hw
  let f : Axis X H → Fin m
    | inl a => (v a).val
    | inr none => l
    | inr (some i) => (u i).val
  have out (a) : (v a).val ≠ l ∧ (v a).val ∉ s := by
    simpa only [W,mem_compl,mem_insert,not_or] using (v a).property
  have inj : Function.Injective f := by
    rintro (a | _ | i) (b | _ | j) e
    · exact congrArg inl (v.injective (Subtype.ext e))
    · exact ((out a).1 e).elim
    · exact ((out a).2 ((show (v a).val = (u j).val from e).symm ▸ (u j).property)).elim
    · exact ((out b).1 e.symm).elim
    · rfl
    · exact (hl ((show l = (u j).val from e).symm ▸ (u j).property)).elim
    · exact ((out b).2 ((show (u i).val = (v b).val from e) ▸ (u i).property)).elim
    · exact (hl ((show (u i).val = l from e) ▸ (u i).property)).elim
    · exact congrArg (fun z => inr (some z)) (u.injective (Subtype.ext e))
  have size : Fintype.card (Axis X H) = Fintype.card (Fin m) := by
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_fin,← Nat.add_assoc,hc]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩),
    rfl,fun _ => rfl,fun a => (out a).2⟩

private theorem pencil_equiv (hf : Free A) (ho : (L,T) ∉ A)
    (he : rowDeg A L = colDeg A T)
    (hm : ∀ l, l ≠ L → ∃ x, (L,x) ∈ A ∧ (l,x) ∈ A) :
    ∃ u : ↥(col A T) ≃ ↥(row A L), ∀ l, (l.val,(u l).val) ∈ A := by
  have hit (l : ↥(col A T)) : ∃ p : ↥(row A L), (l.val,p.val) ∈ A := by
    have hn : l.val ≠ L := fun e => ho (e ▸ mem_col.mp l.property)
    obtain ⟨p,hp,h⟩ := hm _ hn
    exact ⟨⟨p,mem_row.mpr hp⟩,h⟩
  obtain ⟨v,hv⟩ := Classical.skolem.mp hit
  have inj : Function.Injective v := by
    intro l r e
    have hn : T ≠ (v r).val := fun h => ho (h.symm ▸ mem_row.mp (v r).property)
    exact Subtype.ext (hf.row_eq hn (mem_col.mp l.property) (e ▸ hv l)
      (mem_col.mp r.property) (hv r))
  have card : Fintype.card ↥(col A T) = Fintype.card ↥(row A L) := by
    rw [Fintype.card_coe,Fintype.card_coe]; exact he.symm
  exact ⟨Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨inj,card⟩),hv⟩

omit [Fintype X] [Fintype H] in
/-- Record each remaining line's unique intersection with L. -/
private theorem record_hits (hf : Free A) (hm : ∀ l, l ≠ L → ∃ x, (L,x) ∈ A ∧ (l,x) ∈ A)
    (f g : Axis X H ≃ Fin m) (hfL : f (inr none) = L) (u : H ≃ ↥(row A L))
    (hg : ∀ i, g (inr (some i)) = (u i).val) :
    ∃ b : X → H, ∀ a i, (f (inl a),g (inr (some i))) ∈ A ↔ i = b a := by
  have ne (a) : f (inl a) ≠ L := by rw [← hfL, f.injective.ne_iff]; simp
  have hit (a) : ∃ i, (f (inl a),g (inr (some i))) ∈ A := by
    obtain ⟨p,hp,h⟩ := hm _ (ne a)
    obtain ⟨i,hi⟩ := u.surjective ⟨p,mem_row.mpr hp⟩
    exact ⟨i,by rw [hg,hi]; exact h⟩
  obtain ⟨b,hb⟩ := Classical.skolem.mp hit
  have onL (i) : (L,g (inr (some i))) ∈ A := by rw [hg]; exact mem_row.mp (u i).property
  refine ⟨b,fun a i => ⟨fun h => ?_,fun e => e.symm ▸ hb a⟩⟩
  exact Option.some.inj (inr.inj (g.injective
    (hf.col_eq (ne a) h (onL i) (hb a) (onL _))))

/-- The two stars and the degrees away from them suffice. No coordinates, full
families or plane are assumed. -/
theorem cut {H : Type} [Fintype H] [DecidableEq H]
    (hc : Fintype.card (Body q) + Fintype.card H + 1 = m)
    (hf : Free A) (ho : (L,T) ∉ A) (hl : rowDeg A L = Fintype.card H)
    (ht : colDeg A T = Fintype.card H)
    (hm : ∀ l, l ≠ L → ∃ x, (L,x) ∈ A ∧ (l,x) ∈ A)
    (hj : ∀ x, x ≠ T → ∃ l, (l,T) ∈ A ∧ (l,x) ∈ A)
    (hr : ∀ l, l ≠ L → (l,T) ∉ A → rowDeg A l = k q)
    (hp : ∀ p, p ≠ T → (L,p) ∉ A → colDeg A p = k q) :
    ∃ (C : Inc (Body q) (Body q)) (b d : Body q → H) (f g : Axis (Body q) H ≃ Fin m),
      f (inr none) = L ∧ g (inr none) = T ∧ reindex f g (fan C b d) = A ∧
      Free (fan C b d) ∧ Regular q C := by
  obtain ⟨u,hu⟩ := pencil_equiv hf ho (hl.trans ht.symm) hm
  let r : H ≃ ↥(col A T) := Fintype.equivOfCardEq (by rw [Fintype.card_coe]; exact ht.symm)
  let t := r.trans u
  obtain ⟨f,fl,fi,fo⟩ := enumerate L (col A T) (mt mem_col.mp ho) r hc
  obtain ⟨g,gt,gi,go⟩ := enumerate T (row A L) (mt mem_row.mp ho) t hc
  obtain ⟨b,hb⟩ := record_hits hf hm f g fl t gi
  have ht' : ∀ p, p ≠ T → ∃ l, (T,l) ∈ transpose A ∧ (p,l) ∈ transpose A := by
    simpa only [mem_transpose] using hj
  have aux : ∃ d : Body q → H, ∀ p i, (f (inr (some i)),g (inl p)) ∈ A ↔ i = d p := by
    have tr := record_hits (L := T) hf.transpose ht' g f gt
    rw [row_transpose] at tr
    simpa only [mem_transpose] using tr r fi
  obtain ⟨d,hd⟩ := aux
  have fiT (i) : (f (inr (some i)),T) ∈ A := by rw [fi]; exact mem_col.mp (r i).property
  have Lgi (i) : (L,g (inr (some i))) ∈ A := by rw [gi]; exact mem_row.mp (t i).property
  have pair (i) : (f (inr (some i)),g (inr (some i))) ∈ A := by
    rw [fi,gi]
    exact hu (r i)
  have other (a) : f (inl a) ≠ L := by rw [← fl,f.injective.ne_iff]; simp
  have outside (p) : g (inl p) ≠ T := by rw [← gt,g.injective.ne_iff]; simp
  let C := univ.filter fun z : Body q × Body q => (f (inl z.1),g (inl z.2)) ∈ A
  have he : reindex f g (fan C b d) = A := by
    apply (reindex_eq_iff _ _ _ _).mpr
    rintro (a | _ | i) (p | _ | j)
    · simp [FanCell,C]
    · simp [FanCell,gt,mt mem_col.mpr (fo a)]
    · simp [FanCell,hb]
    · simp [FanCell,fl,mt mem_row.mpr (go p)]
    · simp [FanCell,fl,gt,ho]
    · simp [FanCell,fl,Lgi]
    · simp [FanCell,hd]
    · simp [FanCell,gt,fiT]
    · simp only [mem_fan,FanCell,Option.some.injEq,Option.some_ne_none,false_or]
      constructor
      · rintro rfl
        exact pair _
      · intro h
        have hn : f (inr (some i)) ≠ L := by rw [← fl, f.injective.ne_iff]; simp
        exact Option.some.inj (inr.inj (g.injective (hf.col_eq hn h (Lgi j) (pair i) (Lgi i))))
  refine ⟨C,b,d,f,g,fl,gt,he,(free_reindex_iff f g _).mp (he.symm ▸ hf),?_,?_⟩
  · intro a
    have h := hr _ (other a) (mt mem_col.mpr (fo a))
    rw [← he,rowDeg_reindex,fan_row_old,k] at h
    exact Nat.succ.inj h
  · intro p
    have h := hp _ (outside p) (mt mem_row.mpr (go p))
    rw [← he,colDeg_reindex,fan_col_old,k] at h
    exact Nat.succ.inj h

end Grid.Classes
