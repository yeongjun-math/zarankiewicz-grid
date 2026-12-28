module
import Grid

-- Grid.Local
section
open Grid

section
variable {q : ℕ} {A : Board (n q)} {i p : Fin (n q)}

example : p ∉ missedPoints A p := fun h => (mem_missedPoints.mp h).1 rfl
example : i ∉ avoidLines A i := fun h => (mem_avoidLines.mp h).1 rfl

example (hf : Free A) (he : (i,p) ∉ A) :
    kappa A i p + (row A i ∩ missedPoints A p).card = rowDeg A i ∧
    kappa A i p + (col A p ∩ avoidLines A i).card = colDeg A p ∧
    (paths A i p : Set _).PairwiseDisjoint (pathMarks i p) :=
  ⟨hf.kappa_add_card_missed he, hf.kappa_add_card_avoid he, hf.paths_pairwiseDisjoint i p⟩

example (hf : Free A) {y y' z : Fin (n q)} (h : Path A i p y z)
    (h' : Path A i p y' z) : y = y' := by
  obtain ⟨_, _, hzp, _, hyz, hyp⟩ := h
  obtain ⟨_, _, _, _, hyz', hyp'⟩ := h'
  exact hf.row_eq hzp hyz hyp hyz' hyp'

example (hf : Free A) {y z z' : Fin (n q)} (h : Path A i p y z)
    (h' : Path A i p y z') : z = z' := by
  obtain ⟨_, hyi, _, hiz, hyz, _⟩ := h
  obtain ⟨_, _, _, hiz', hyz', _⟩ := h'
  exact hf.col_eq hyi hyz hiz hyz' hiz'

example (hf : Free A) (hp : v q A p = 0) :
    ((missedPoints A p).card : ℤ) = 1 + F q A p :=
  Noncollinear hf (v_eq_zero_iff.mp hp)

example (hf : Free A) (hi : u q A i = 0) :
    ((avoidLines A i).card : ℤ) = 1 + E q A i :=
  Avoidance hf (u_eq_zero_iff.mp hi)

example (hf : Free A) (hb : Bounded (k q) A) (hi : i ∈ cleanLines q A) :
    ∃! j, j ∈ avoidLines A i :=
  (CleanMate hf hb (mem_cleanLines.mp hi).1 (mem_cleanLines.mp hi).2).1

example (hf : Free A) (hb : Bounded (k q) A) (hp : p ∈ cleanPoints q A) :
    ∃! z, z ∈ missedPoints A p :=
  (CleanMate_dual hf hb (mem_cleanPoints.mp hp).1 (mem_cleanPoints.mp hp).2).1

example (hf : Free A) (hb : Bounded (k q) A) {δ : ℕ} (hd : Defect q A δ)
    (hq : 7 ≤ q) (hδ : δ ≤ k q - 3) (hR : 2 ≤ R q A) (ht : 2 ≤ u q A i) :
    u q A i ≤ ((commonMissed q A i).card : ℤ) := by
  have hk : 8 ≤ k q := Nat.succ_le_succ hq
  have := hd.u_add_R_le hb i
  exact hf.common_lower_of_deficient hb hd (by omega) (mem_X.mpr (by omega))
    (by omega) (Or.inl ht)

example (hf : Free A) (hb : Bounded (k q) A) (hi : Ordinary q (transpose A) p i) :
    k q - 1 + a q A p + (avoidLines A i ∩ X q A).card ≤
      ((row A i).erase p ∩ cleanPoints q A).card + R q A := by
  simpa only [J_transpose, missedPoints_transpose, Y_transpose, col_transpose,
    cleanLines_transpose, S_transpose] using
    hi.clean_other_lower hf.transpose (bounded_transpose_iff.mpr hb)

end

private def B : Board (n 2) :=
  {(0,1), (0,2), (0,3), (1,0), (1,1), (2,0), (2,2), (3,0), (3,4)}

example : Free B := by unfold Free; decide
example : rowDeg B 0 = 3 ∧ colDeg B 0 = 3 ∧ E 2 B 0 = 4 ∧ F 2 B 0 = 3 := by decide
example : missedPoints B 0 = {3,5,6,7} ∧ avoidLines B 0 = {3,4,5,6,7} := by decide
example : (0,0) ∉ B ∧ paths B 0 0 = {(1,1), (2,2)} ∧ kappa B 0 0 = 2 := by decide

private def C : Board (n 1) := {(0,0), (0,1), (1,0), (1,2), (2,1), (2,3), (3,2)}

example : Free C ∧ Bounded (k 1) C := by unfold Free Bounded; decide
example : 0 ∈ cleanLines 1 C ∧ avoidLines C 0 = {3} ∧ u 1 C 3 = 1 ∧
    2 ∈ missedPoints C 1 ∧ v 1 C 2 = 0 ∧ 2 ∈ row C 3 := by decide
example : 0 ∈ cleanPoints 1 C ∧ missedPoints C 0 = {3} ∧ v 1 C 3 = 1 ∧
    2 ∈ avoidLines C 1 ∧ u 1 C 2 = 0 ∧ 2 ∈ col C 3 := by decide
end

-- Grid.Long
section
open Grid
example {q : ℕ} (hq : 7 ≤ q) {A : Board (n q)} (hf : Free A)
    (he : P q + 4 ≤ e A) : Bounded (k q) A := by
  by_contra hu
  have := LongLimit hq hf (by omega) hu
  omega

example {q : ℕ} (hq : 7 ≤ q) {A : Board (n q)} (hf : Free A)
    (he : e A = P q + 3) (hu : ¬ Bounded (k q) A) : HasPlane q :=
  LongPlane hq hf he.ge hu

example {A : Board 58} (hf : Free A) (he : 459 ≤ e A) (hu : ¬ Bounded 8 A) :
    e A = 459 ∧ HasPlane 7 :=
  ⟨LongLimit (q := 7) (by decide) hf he hu, LongPlane (q := 7) (by decide) hf he hu⟩

example {A : Board 158} (hf : Free A) (he : 2044 ≤ e A) (hu : ¬ Bounded 13 A) :
    e A = 2044 ∧ HasPlane 12 :=
  ⟨LongLimit (q := 12) (by decide) hf he hu, LongPlane (q := 12) (by decide) hf he hu⟩
end

-- Grid.Exception
section
open Grid

variable {q δ : ℕ} {A : Board (n q)}
variable (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
variable (hpos : 1 ≤ δ) (hub : δ ≤ k q - 3) (hrs : S q A ≤ R q A)

include hq hf hb hd hpos hub hrs

example (h : δ ≤ R q A * S q A) : Drow q A :=
  (Drow_iff hq hf hb hd hpos hub hrs).1.mpr h

example (h : ¬ Grid.Exception q A δ) : Drow q A :=
  (Drow_iff_not_exception hq hf hb hd hpos hub hrs).mpr h

example (h : ¬ Drow q A) : ∃ s : SplitData q A, s.t + s.h = δ := by
  obtain ⟨he, ⟨s⟩⟩ := XShape hq hf hb hd hpos hub hrs h
  exact ⟨s, s.total.trans he.1.symm⟩

example {i : Fin (n q)} (hi : i ∈ X q A) (h : (S q A : ℤ) < u q A i + J q A i) :
    ∃ s : SplitData q A, s.i = i ∧ (s.t : ℤ) = u q A i ∧ s.t + s.h = δ := by
  obtain ⟨he, s, hs⟩ := XShape_at hq hf hb hd hpos hub hrs hi h
  exact ⟨s, hs, s.u_i.symm.trans (congrArg _ hs), s.total.trans he.1.symm⟩
end

-- Grid.Small
section
open Grid
variable {q δ : ℕ} {A : Board (n q)} {i j x y p : Fin (n q)}
example (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A (k q - 3)) (hrs : S q A ≤ R q A) (hs : R q A + S q A < k q)
    (hD : Drow q A) : ∃ B, Completes (k q) A B := by
  have hk : 8 ≤ k q := Nat.succ_le_succ hq
  exact Small hq hf hb hd (by omega) le_rfl hrs hs hD
example (h : Small.Hyp q A δ) (hp : p ∈ Small.Q q A i) :
    (i,p) ∉ A ∧ kappa A i p = 0 ∧ Free (insert (i,p) A) := h.single hp
example (h : Small.Hyp q A δ) (hne : i ≠ j) :
    (row (Small.filled q A) i ∩ row (Small.filled q A) j).card ≤ 1 := h.simultaneous i j hne
example (h : Small.Hyp q A δ) (p) : colDeg (Small.filled q A) p = k q :=
  h.completes.2.2.2 p
example (h : Small.Hyp q A δ) (hx : Ordinary q A i x) (hy : Ordinary q A i y) :
    u q A i ≤ ((missedPoints A x ∩ missedPoints A y).card : ℤ) := h.inter_lower hx hy
example (h : Small.Hyp q A δ) (ht : u q A i = 1)
    (hw : (avoidLines A i ∩ X q A).card = k q - 4) (he : E q A i = 0) :
    u q A i ≤ ((commonMissed q A i).card : ℤ) :=
  h.boundary_lower h.at_most_one h.unique_clean ht hw he
example (h : Small.Hyp q A δ) :
    Small.filled q A = A ∪ Z A ∧ ∀ B, Completes (k q) A B → B = Small.filled q A := by
  have := h.upper
  exact Forced h.hq h.defect (by omega) h.completes
end

-- Grid.Large
section
open Grid

variable {q δ : ℕ} {A : Board (n q)}

example (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A δ) (hpos : 1 ≤ δ) (hupp : δ ≤ k q - 3)
    (hr : S q A ≤ R q A) (hl : k q ≤ R q A + S q A)
    (hD : Drow q A) (hs : Saturated A) : ¬ UnitBoth q A :=
  Large hq hf hb hd hpos hupp hr hl hD hs

example (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A)
    (hd : Defect q A (k q - 3)) (hr : S q A ≤ R q A) (he : R q A + S q A = k q)
    (hD : Drow q A) (hs : Saturated A) (hu : UnitBoth q A) : False :=
  Large hq hf hb hd (by unfold k; omega) le_rfl hr he.ge hD hs hu

example (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ + 3 ≤ k q) (hs : Saturated A) (hu : UnitBoth q A)
    (hR : 4 ≤ R q A) {i x p : Fin (n q)} (hi : u q A i = 1) (hJ : J q A i = 1)
    (hx : Ordinary q A i x) (hp : p ∈ missedPoints A x) : kappa A i p = 2 := by
  open Grid.LargeProof in
    have ht : ∀ ⦃j b⦄, (j,b) ∉ A → u q A j = 1 → 2 ≤ kappa A j b :=
      fun _ _ he hj => unit_two hq hf hb hd hδ hs hu he hj
    have h := two_partners hf hb hd hδ ht (fun _ hj => unit_pos hq hf hb hd hδ ht hj)
      (fun _ _ he hj => r_bound hf hb hd hδ hR hs
        (fun _ _ h' hv => unit_col_two hq hf hb hd hδ hs hu h' hv) he hj) hi
    obtain ⟨_, hl, hh⟩ := (h hx).2.1 hp
    omega
end

-- Grid.Induction
section
namespace Grid
variable {q δ : ℕ} {A : Board (n q)}

example (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A 0) :
    Completes (k q) A A :=
  ⟨Finset.Subset.refl _, hf, hd.regular_of_zero hb⟩

example (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hub : δ ≤ k q - 3) (hle : k q * n q ≤ e A + R q A * S q A) :
    ∃ B, Completes (k q) A B ∧ B = A ∪ Z A ∧ ∀ C, Completes (k q) A C → C = B := by
  rw [← hd] at hle
  obtain ⟨B, hc⟩ := (completes_iff_defect_le hq hf hb hd hub).mpr (Nat.le_of_add_le_add_left hle)
  exact ⟨B, hc, Forced hq hd (by omega) hc⟩

example (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hpos : 1 ≤ δ) (hub : δ ≤ k q - 3) (hn : ¬ ∃ B, Completes (k q) A B) :
    Exception q A δ := by
  obtain ⟨h₁, h₂, h₃⟩ := BCore hq hf hb hd hpos hub
  exact not_not.mp fun h => hn (h₁.mpr (h₂.mpr (h₃.mpr h)))

example (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hpos : 1 ≤ δ) (hub : δ ≤ k q - 3) (hs : R q A + S q A = k q) :
    ¬ Saturated A := by
  have hn : ¬ Exception q A δ := by
    have hk : 8 ≤ k q := Nat.succ_le_succ hq
    rintro ⟨_, ⟨h, h'⟩ | ⟨h, h'⟩⟩ <;> omega
  exact (BCore hq hf hb hd hpos hub).1.mp (completes_of_not_exception hq hf hb hd hub hn)

example {D : Board (n 7)} (hf : Free D) (hb : Bounded (k 7) D) (hd : Defect 7 D 5)
    (hr : R 7 D = 2) (hs : S 7 D = 2) : Saturated D ∧ ¬ ∃ B, Completes (k 7) D B := by
  have he : Exception 7 D 5 := ⟨rfl, .inr ⟨hr, hs⟩⟩
  have hsat := he.saturated (by decide) hf hb hd
  exact ⟨hsat, fun ⟨_, hc⟩ => hc.not_saturated hd (by decide) hsat⟩

example {D : Board (n 12)} (hf : Free D) (hb : Bounded (k 12) D) (hd : Defect 12 D 10)
    (hle : 10 ≤ R 12 D * S 12 D) : ∃ B, Completes (k 12) D B :=
  (completes_iff_defect_le (by decide) hf hb hd (by decide)).mpr hle

example (hq : 7 ≤ q) (hf : Free A) (hb : Bounded (k q) A) (hd : Defect q A δ)
    (hδ : δ < k q - 3) : ∃ B, Completes (k q) A B :=
  completes_of_not_exception hq hf hb hd hδ.le (fun he => hδ.ne he.1)

end Grid
end

-- Grid.Restore
section
open Grid

variable {q δ : ℕ} {A : Board (n q)} (hq : 7 ≤ q) (hf : Free A)
  (hb : Bounded (k q) A) (hd : Defect q A δ) (hpos : 1 ≤ δ) (hub : δ ≤ k q - 3)
  (hrs : S q A ≤ R q A)

include hq hf hb hd hpos hub hrs in
example (hn : ¬ Drow q A) : HasPlane q := by
  obtain ⟨s⟩ := (XShape hq hf hb hd hpos hub hrs hn).2
  exact XPlane hq hf s

include hq hf hb hd hpos hub hrs in
example (he : Grid.Exception q A δ) : HasPlane q :=
  he.hasPlane hq hf hb hd hpos hub hrs

include hq hf hb hd hpos hub hrs in
example {i : Fin (n q)} (hi : i ∈ X q A) (hv : (S q A : ℤ) < u q A i + J q A i) :
    ∃ s : SplitData q A, s.i = i ∧ HasPlane q := by
  obtain ⟨_, s, hs⟩ := XShape_at hq hf hb hd hpos hub hrs hi hv
  exact ⟨s, hs, XPlane hq hf s⟩

example {B : Board (n 7)} (h : Free B) (s : SplitData 7 B) :
    s.outside.card = 42 ∧ s.links.card = 7 ∧ HasPlane 7 :=
  ⟨s.card_outside (by decide), s.card_links (by decide) h, XPlane (by decide) h s⟩

example {B : Board (n 12)} (h : Free B) (s : SplitData 12 B) :
    s.outside.card = 132 ∧ s.links.card = 12 ∧ HasPlane 12 :=
  ⟨s.card_outside (by decide), s.card_links (by decide) h, XPlane (by decide) h s⟩
end

-- Grid.Main
namespace Grid
variable {q : ℕ} {A : Board (n q)} (hq : 7 ≤ q) (hf : Free A)

example (hb : Bounded (k q) A) (hd : Defect q A 0) :
    A = A ∪ Z A ∧ ∀ C, Completes (k q) A C → C = A := by
  have hA : Completes (k q) A A := ⟨Finset.Subset.refl _, hf, hd.regular_of_zero hb⟩
  rw [Defect, k_mul_n, k] at hd
  exact (Criterion hq hf (by omega)).2 A hA

example (he : P q + 3 ≤ e A) (hb : Bounded (k q) A)
    (h : k q * n q ≤ e A + R q A * S q A) : Completes (k q) A (A ∪ Z A) := by
  obtain ⟨test, forced⟩ := Criterion hq hf he
  obtain ⟨B, hc⟩ := test.mpr ⟨hb, h⟩
  exact (forced B hc).1 ▸ hc

example (he : P q + 3 ≤ e A) (hu : ¬ Bounded (k q) A) :
    ¬ ∃ B, Completes (k q) A B :=
  fun hc => hu ((Criterion hq hf he).1.mp hc).1

example (he : e A = P q + 3)
    (hx : (R q A = 1 ∧ S q A = 1) ∨ (R q A = 2 ∧ S q A = 2)) :
    HasPlane q := by
  apply Boundary hq hf he
  intro hc
  have := ((completes_iff_max hq hf he.ge).mp hc).2 he
  rcases hx with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> omega

example (he : e A = P q + 3) (hb : Bounded (k q) A) (h : 3 ≤ S q A) :
    ∃ B, Completes (k q) A B :=
  (completes_iff_max hq hf he.ge).mpr ⟨hb, fun _ => h.trans (le_max_right _ _)⟩

example {t : ℕ} (ht : t ≤ q - 3) : Good q t :=
  good_antitone q ht (CA hq)

example : Exact q (q - 3) ↔
    Good q (q - 3) ∧ ∀ t, Good q t → t ≤ q - 3 :=
  exact_iff_greatest

example {B : Board 58} (h : Free B) (he : 460 ≤ e B) : ∃ C, Completes 8 B C :=
  (CAunique7 h he).exists

example {B : Board 158} (h : Free B) (he : 2045 ≤ e B) : ∃! C, Completes 13 B C :=
  CAunique12 h he

example : Exact 7 4 ↔ HasPlane 7 := CB7
example : Exact 12 9 ↔ HasPlane 12 := CB12
example : ¬ HasPlane 12 → Good 12 10 := good12_of_not_hasPlane

end Grid
