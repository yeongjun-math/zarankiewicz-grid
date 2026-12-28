module

public import Grid.Paths.Disjoint

/-! The path remaining at the vacated cell in the row exchange of direct-16 II. -/

public section

namespace Grid

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
variable {A : Inc I C} {i y : I} {p z : C}

/-- Moving (y,p) to (i,p) breaks the unique path at (i,p). At the old position
the reversed path is unique. Erasure left none and insertion adds at most one. -/
theorem Free.exchange (hf : Free A) (hp : Path A i p y z) (hone : kappa A i p = 1) :
    let B := insert (i, p) (A.erase (y, p))
    Free B ∧ (y, p) ∉ B ∧ Path B y p i z ∧ kappa B y p = 1 := by
  let D := A.erase (y, p)
  let B := insert (i, p) D
  have hDA : D ⊆ A := Finset.erase_subset _ _
  have hDB : D ⊆ B := Finset.subset_insert _ _
  have hD := hf.mono hDA
  have hi : (i, p) ∉ D := fun h => hp.1 (hDA h)
  have hy : (y, p) ∉ D := Finset.notMem_erase _ _
  have hB : Free B := by
    apply (hD.insert_iff hi).mpr
    apply kappa_eq_zero_iff.mpr
    intro a b h
    have eq := (h.mono hDA hp.1).eq_of_kappa_eq_one hp hone
    have ha := (Prod.mk.inj eq).1
    subst a
    obtain ⟨_, _, _, _, _, hyp⟩ := h
    exact hy hyp
  obtain ⟨_, hyi, hzp, hiz, hyz, hyp⟩ := hp
  have he : (y, p) ∉ B := by simp [B, hyi, hy]
  have hrev : Path B y p i z := by
    refine ⟨he, hyi.symm, hzp, hDB ?_, hDB ?_, Finset.mem_insert_self _ _⟩
    · exact Finset.mem_erase.mpr ⟨fun eq => hzp (Prod.mk.inj eq).2, hyz⟩
    · exact Finset.mem_erase.mpr ⟨fun eq => hzp (Prod.mk.inj eq).2, hiz⟩
  refine ⟨hB, he, hrev, ?_⟩
  have hzero : kappa D y p = 0 := by
    apply (hD.insert_iff hy).mp
    rw [show insert (y, p) D = A from Finset.insert_erase hyp]
    exact hf
  have hle := kappa_le_add_card_sdiff hDB hB he
  have hdiff : B \ D = {(i, p)} := Finset.insert_sdiff_cancel hi
  rw [hzero, hdiff, Finset.card_singleton, Nat.zero_add] at hle
  exact Nat.le_antisymm hle (kappa_pos_iff.mpr ⟨i, z, hrev⟩)

end Grid
