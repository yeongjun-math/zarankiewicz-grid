module

public import Grid.Classes.PlaneCut
public import Grid.Classes.Alignment
public import Grid.Classes.LongDegrees
public import Grid.Classes.Disjoint
import Grid.Davies.Bridge

/-! Type II exhaustion. Apply the original-label count twice, once on each
axis. The second distinguished line has to be the original L. -/

public section
namespace Grid.Classes
open Sum

variable {q : ℕ} {A : Board (n q)}

/-- A concrete cut at the given long row. The two numberings return to A,
not just to some board with the same number of marks. -/
theorem cut_long_row (hq : 7 ≤ q) (dv : DV1 q) (minus : DV2minus q)
    (hf : Free A) (he : e A = P q + 3) {L : Fin (n q)} (hl : k q < rowDeg A L) :
    ∃ (C : Inc (Body q) (Body q)) (b d : Body q → Slot q) (f g : SplitAxis q ≃ Fin (n q)),
      f (inr none) = L ∧ (L,g (inr none)) ∉ A ∧ reindex f g (fan C b d) = A ∧
      Free (fan C b d) ∧ Regular q C := by
  obtain ⟨len,hm,T,ho,ht,hp⟩ := long_star hq dv minus hf he hl
  have hdual : k q < rowDeg (transpose A) T := by rw [rowDeg_transpose,ht,k]; omega
  obtain ⟨_,hj,J,_,_,hr⟩ :=
    long_star hq dv minus hf.transpose ((e_transpose A).trans he) hdual
  simp only [mem_transpose,colDeg_transpose] at hj hr
  have eq : L = J := by
    by_contra hn
    exact hl.ne (hr L hn ho).symm
  subst J
  have hc : Fintype.card (Body q) + Fintype.card (Slot q) + 1 = n q := by
    have hs := split_size hq
    rw [Fintype.card_sum,Fintype.card_option,← Nat.add_assoc] at hs
    exact hs
  have slots : Fintype.card (Slot q) = q + 2 := by rw [Fintype.card_option,Fintype.card_fin,k]
  obtain ⟨C,b,d,f,g,fl,gt,hA,hfree,hreg⟩ :=
    cut hc hf ho (len.trans slots.symm) (ht.trans slots.symm) hm hj hr hp
  exact ⟨C,b,d,f,g,fl,by rwa [gt],hA,hfree,hreg⟩

theorem LongType.of_row (hq : 7 ≤ q) (hf : Free A) (he : e A = P q + 3)
    {L : Fin (n q)} (hl : k q < rowDeg A L) : LongType q A := by
  obtain ⟨_,_,_,f,g,_,_,heq,hfr,hr⟩ :=
    cut_long_row hq (Davies.dv1 hq) (Davies.dv2minus hq) hf he hl
  exact long_of_fan hq hfr hr ⟨f,g,.inl heq.symm⟩

theorem LongType.of_unbounded (hq : 7 ≤ q) (hf : Free A) (he : e A = P q + 3)
    (hu : ¬ Bounded (k q) A) : LongType q A := by
  by_cases hr : ∀ i, rowDeg A i ≤ k q
  · have hn : ¬ ∀ p, colDeg A p ≤ k q := fun hc => hu ⟨hr,hc⟩
    obtain ⟨T,ht⟩ := not_forall.mp hn
    exact (dual_types A).2.1.mp (of_row (L := T) hq hf.transpose
      ((e_transpose A).trans he) (by rw [rowDeg_transpose]; exact Nat.lt_of_not_ge ht))
  · obtain ⟨L,hl⟩ := not_forall.mp hr
    exact of_row hq hf he (Nat.lt_of_not_ge hl)

end Grid.Classes
