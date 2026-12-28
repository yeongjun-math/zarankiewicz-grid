module

public import Grid.Classes.Cut

/-! Equivalence of the full-family data and the construction starting from a
specified nonincident pair in an arbitrary plane. -/

public section
namespace Grid.Classes
open Finset Sum Long

variable {q : ℕ} {P₀ : Board (N q)} {L T : Fin (N q)}
  {C : Inc (Body q) (Body q)} {x y : Body q → Dir q}

/-- The cut is identified by its cells. Its size, degrees and separation follow. -/
theorem IsCut.frame (h : IsCut q P₀ L T C x y) (hp : Plane q P₀) : Frame q C x y := by
  obtain ⟨f,g,_,_,he⟩ := h
  have hf := (free_reindex_iff f g _).mp (he.symm ▸ hp.free : Free (reindex f g (fan C x y)))
  have hr := (regular_reindex_iff f g _).mp
    (he.symm ▸ hp.1 : Regular (k q) (reindex f g (fan C x y)))
  refine ⟨free_core_of_fan hf,⟨?_,?_⟩,fits_of_free_fan hf,?_,?_⟩
  · intro a
    exact Nat.succ.inj ((fan_row_old C x y a).symm.trans (hr.1 _))
  · intro p
    exact Nat.succ.inj ((fan_col_old C x y p).symm.trans (hr.2 _))
  · intro i
    have h : (fiber x i).card + 2 = q + 1 := (fan_col_pair C x y i).symm.trans (hr.2 _)
    omega
  · intro i
    have h : (fiber y i).card + 2 = q + 1 := (fan_row_pair C x y i).symm.trans (hr.1 _)
    omega

/-- Delete L, all lines through T, T, and the points of L. The remaining square
and its two labelings reconstruct this very plane with L and T in place. -/
theorem cut_plane (hq : 7 ≤ q) (hp : Plane q P₀) (ho : (L,T) ∉ P₀) :
    ∃ C x y, IsCut q P₀ L T C x y ∧ Frame q C x y := by
  have hc : Fintype.card (Body q) + Fintype.card (Dir q) + 1 = N q := by
    rw [Fintype.card_fin,Fintype.card_fin,k,N]
    have : 0 < q ^ 2 := Nat.pow_pos (by omega)
    omega
  have hm (l) (hl : l ≠ L) : ∃ x, (L,x) ∈ P₀ ∧ (l,x) ∈ P₀ := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (row P₀ L ∩ row P₀ l).card by
      rw [hp.2.1 L l hl.symm]; decide)
    exact ⟨x,by simpa only [mem_inter,mem_row] using hx⟩
  have hj (x) (hx : x ≠ T) : ∃ l, (l,T) ∈ P₀ ∧ (l,x) ∈ P₀ := by
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (col P₀ T ∩ col P₀ x).card by
      rw [hp.2.2 T x hx.symm]; decide)
    exact ⟨l,by simpa only [mem_inter,mem_col] using hl⟩
  obtain ⟨D,b,d,f,g,fl,gt,he,_⟩ := cut (q := q) (H := Dir q) hc hp.free ho
    ((hp.1.1 L).trans (Fintype.card_fin _).symm) ((hp.1.2 T).trans (Fintype.card_fin _).symm)
    hm hj (fun i _ _ => hp.1.1 i) (fun p _ _ => hp.1.2 p)
  have h : IsCut q P₀ L T D b d := ⟨f,g,fl,gt,he⟩
  exact ⟨D,b,d,h,h.frame hp⟩

/-- A formulation quantifying over actual marked planes, equivalent to the
coordinate definition of type II. -/
theorem LongType.iff_plane (hq : 7 ≤ q) {A : Board (n q)} :
    LongType q A ↔
      ∃ P₀ L T C x y U V, Plane q P₀ ∧ (L,T) ∉ P₀ ∧ IsCut q P₀ L T C x y ∧
        (Same x y U V ∨ Cross C x y U V) ∧ Realizes (splitFan C x y U V) A := by
  constructor
  · rintro ⟨D,b,d,U,V,h,hp,ha⟩
    obtain ⟨B,l,t,hB,ho,hc⟩ := h.to_plane hq
    exact ⟨B,l,t,D,b,d,U,V,hB,ho,hc,hp,ha⟩
  · rintro ⟨B,l,t,D,b,d,U,V,hB,_,hc,hp,ha⟩
    exact ⟨D,b,d,U,V,hc.frame hB,hp,ha⟩

/-- Any numbering of any legal plan on the specified cut gives a type II board. -/
theorem IsCut.construct (h : IsCut q P₀ L T C x y) (hp : Plane q P₀)
    {U V : Finset (Body q)} (hs : Same x y U V ∨ Cross C x y U V)
    (f g : SplitAxis q ≃ Fin (n q)) :
    LongType q (reindex f g (splitFan C x y U V)) :=
  ⟨C,x,y,U,V,h.frame hp,hs,f,g,.inl rfl⟩

end Grid.Classes
