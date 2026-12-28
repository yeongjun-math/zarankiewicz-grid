module

public import Grid.Classes.Pieces

/-! Align the two decompositions simultaneously. A slot in use on just one side
still has a direction. The slot left over after choosing one per direction may
be empty on both sides. -/

public section
namespace Grid.Classes
open Finset Long

section
variable {I X : Type} [Fintype I] [DecidableEq I]

/-- Complete an injection to a permutation by filling the unique unused slot. -/
private theorem extend_labels (f : I → Option I) (hf : Function.Injective f) :
    ∃ u : Equiv.Perm (Option I), ∀ i, u (some i) = f i := by
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image f).card < (univ : Finset (Option I)).card by
      rw [card_image_of_injective _ hf, card_univ, card_univ, Fintype.card_option]
      omega)
  have ne (i) : f i ≠ z := fun e => hz (mem_image.mpr ⟨i,mem_univ _,e⟩)
  let v : Option I → Option I := fun a => a.elim z f
  have hv : Function.Injective v := by
    rintro (_ | i) (_ | j) h <;> simp only [v, Option.elim] at h
    · rfl
    · exact (ne j h.symm).elim
    · exact (ne i h).elim
    · exact congrArg some (hf h)
  exact ⟨Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr
    ⟨hv,rfl⟩), fun _ => rfl⟩

/-- In a refinement into k+1 labeled pieces at most one of k nonempty
families uses more than one slot. No surjectivity onto slots is needed. -/
private theorem only_split [Nonempty I] {y : X → I} {d : X → Option I}
    (hy : Function.Surjective y) (hd : ∀ p r, d p = d r → y p = y r) :
    ∃ j, ∀ p r, y p = y r → y p ≠ j → d p = d r := by
  obtain ⟨pick,hp⟩ := Classical.skolem.mp (show ∀ i, ∃ p, y p = i from hy)
  have inj : Function.Injective (fun i => d (pick i)) := by
    intro i k h
    simpa only [hp] using hd _ _ h
  obtain ⟨u,hu⟩ := extend_labels _ inj
  have ordinary (p : X) (h : d p ≠ u none) : d p = u (some (y p)) := by
    obtain ⟨_ | i,hi⟩ := u.surjective (d p)
    · exact (h hi.symm).elim
    · have e := hd p (pick i) (hi.symm.trans (hu i))
      rw [hp] at e
      rw [e,hi]
  obtain ⟨j,hj⟩ : ∃ j, ∀ p, d p = u none → y p = j := by
    by_cases hu : ∃ p, d p = u none
    · obtain ⟨p,h⟩ := hu
      exact ⟨y p, fun r e => hd r p (e.trans h.symm)⟩
    · exact ⟨Classical.arbitrary I,fun p e => (hu ⟨p,e⟩).elim⟩
  refine ⟨j,fun p r e h => ?_⟩
  rw [ordinary p (fun hp => h (hj p hp)), ordinary r (fun hr => h (e.trans (hj r hr))),e]

omit [Fintype I] in
private theorem recover_piece [Fintype X] [DecidableEq X] {x : X → I}
    {b : X → Option I} {u : Equiv.Perm (Option I)}
    (h : ∀ i a, b a = u (some i) → x a = i) :
    b = u ∘ piece x (fiber b (u none)) := by
  funext a
  obtain ⟨_ | i,hi⟩ := u.surjective (b a)
  · simp [piece,hi.symm]
  · have ha := h i a hi.symm
    simp [piece,ha,← hi]

end

variable {q : ℕ} {C : Inc (Body q) (Body q)} {x y : Body q → Dir q}
  {b d : Body q → Slot q}

namespace Frame

/-- The k intact pairs of labels can be chosen simultaneously. For directions
other than the possible split column direction, choose a column. In that last
direction choose a row. A whole column family rules out any wrong row partner. -/
private theorem aligned (h : Frame q C x y) (hq : 7 ≤ q) (s : Fits C b d)
    (hb : ∀ a a', b a = b a' → x a = x a')
    (hd : ∀ p r, d p = d r → y p = y r) :
    ∃ u : Equiv.Perm (Slot q), (∀ i a, b a = u (some i) → x a = i) ∧
      ∀ i p, d p = u (some i) → y p = i := by
  have hx : Function.Surjective x := by
    intro i
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (fiber x i).card by rw [h.xsize]; omega)
    exact ⟨a,mem_fiber.mp ha⟩
  have hy : Function.Surjective y := by
    intro i
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (fiber y i).card by rw [h.ysize]; omega)
    exact ⟨p,mem_fiber.mp hp⟩
  have : Nonempty (Dir q) := ⟨⟨0, Nat.succ_pos q⟩⟩
  obtain ⟨j,hj⟩ := only_split hy hd
  have matched (a p) (e : b a = d p) (hp : y p ≠ j) : x a = y p := by
    by_contra hn
    obtain ⟨r,⟨hr,he⟩,_⟩ := h.match_row a (y p) hn
    exact s.gap a r hr (e.trans (hj p r he.symm hp))
  have good (i : Dir q) : ∃ l, ((∃ a, b a = l) ∨ ∃ p, d p = l) ∧
      (∀ a, b a = l → x a = i) ∧ ∀ p, d p = l → y p = i := by
    by_cases hi : i = j
    · subst i
      obtain ⟨a,ha⟩ := hx j
      refine ⟨b a,.inl ⟨a,rfl⟩,fun r e => (hb r a e).trans ha,?_⟩
      intro p e
      by_contra hn
      exact hn ((matched a p e.symm hn).symm.trans ha)
    · obtain ⟨p,hp⟩ := hy i
      exact ⟨d p,.inr ⟨p,rfl⟩,fun a e => (matched a p e (hp ▸ hi)).trans hp,
        fun r e => (hd r p e).trans hp⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp good
  have hinj : Function.Injective f := by
    intro i k e
    rcases (hf i).1 with ⟨a,ha⟩ | ⟨p,hp⟩
    · exact ((hf i).2.1 a ha).symm.trans ((hf k).2.1 a (ha.trans e))
    · exact ((hf i).2.2 p hp).symm.trans ((hf k).2.2 p (hp.trans e))
  obtain ⟨u,hu⟩ := extend_labels f hinj
  exact ⟨u,fun i a e => (hf i).2.1 a (e.trans (hu i)),
    fun i p e => (hf i).2.2 p (e.trans (hu i))⟩

/-- Exhaustion by the two plans, with a single permutation of the paired slots.
Both sides of the extra slot, including empty ones, are reconstructed exactly. -/
theorem plans (h : Frame q C x y) (hq : 7 ≤ q) (s : Fits C b d) :
    ∃ (U V : Finset (Body q)) (u : Equiv.Perm (Slot q)),
      (Same x y U V ∨ Cross C x y U V) ∧ b = u ∘ piece x U ∧ d = u ∘ piece y V := by
  have hb := h.refines hq s
  have hd := h.dual.refines hq (b := d) (d := b)
    (fits_of_free_fan (by rw [← transpose_fan]; exact (s.free_fan h.free).transpose))
  obtain ⟨u,hu,hv⟩ := h.aligned hq s hb hd
  let U := fiber b (u none)
  let V := fiber d (u none)
  refine ⟨U,V,u,?_,recover_piece hu,recover_piece hv⟩
  have subx (a) (ha : a ∈ U) : U ⊆ fiber x (x a) :=
    fun r hr => mem_fiber.mpr (hb r a ((mem_fiber.mp hr).trans (mem_fiber.mp ha).symm))
  have suby (p) (hp : p ∈ V) : V ⊆ fiber y (y p) :=
    fun r hr => mem_fiber.mpr (hd r p ((mem_fiber.mp hr).trans (mem_fiber.mp hp).symm))
  rcases U.eq_empty_or_nonempty with e | ⟨a,ha⟩
  · left
    rcases V.eq_empty_or_nonempty with e' | ⟨p,hp⟩
    · exact ⟨⟨0,Nat.succ_pos q⟩,by rw [e]; exact empty_subset _,by rw [e']; exact empty_subset _⟩
    · exact ⟨y p,by rw [e]; exact empty_subset _,suby p hp⟩
  rcases V.eq_empty_or_nonempty with e | ⟨p,hp⟩
  · exact .inl ⟨x a,subx a ha,by rw [e]; exact empty_subset _⟩
  by_cases e : x a = y p
  · exact .inl ⟨y p,e ▸ subx a ha,suby p hp⟩
  exact .inr ⟨x a,y p,e,⟨a,ha⟩,⟨p,hp⟩,subx a ha,suby p hp,
    fun r hr t ht hrt => s.gap r t hrt ((mem_fiber.mp hr).trans (mem_fiber.mp ht).symm)⟩

/-- An arbitrary pairing of all the slots is free exactly for the two plans.
The same permutation relabels both sides, even when a slot is empty. -/
theorem free_iff_plans (h : Frame q C x y) (hq : 7 ≤ q) :
    Free (fan C b d) ↔
    ∃ (U V : Finset (Body q)) (u : Equiv.Perm (Slot q)),
      (Same x y U V ∨ Cross C x y U V) ∧ b = u ∘ piece x U ∧ d = u ∘ piece y V := by
  refine ⟨fun hf => h.plans hq (fits_of_free_fan hf),?_⟩
  rintro ⟨U,V,u,hp,rfl,rfl⟩
  rw [← fan_relabel,free_reindex_iff]
  exact h.split_free hp

end Frame

/-- A labeled fan with arbitrary compatible pieces is already one of the
two constructions up to a simultaneous relabeling of D_h and x_h. -/
theorem long_of_fan {A : Board (n q)} (hq : 7 ≤ q) (hf : Free (fan C b d))
    (hr : Regular q C) (ha : Realizes (fan C b d) A) : LongType q A := by
  obtain ⟨hc,s⟩ := free_fan_iff.mp hf
  obtain ⟨x,y,h⟩ := frame_of_pieces (q := q) ⟨hq,Fintype.card_fin _,hc,hr⟩ s
  obtain ⟨U,V,u,hp,rfl,rfl⟩ := h.plans hq s
  rw [← fan_relabel] at ha
  exact ⟨C,x,y,U,V,h,hp,ha.of_reindex⟩

end Grid.Classes
