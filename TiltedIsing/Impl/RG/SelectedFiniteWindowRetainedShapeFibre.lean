-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedShape
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedFibre
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedSubsetInverse

/-! # The exterior fibre of the sorted positive occurrence shape -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1

/-- With the same retained subset and the same black and white
occurrence roles, every sorted pick is the pick of exactly one of the
selected positive shapes formed from the exterior permutations. -/
theorem finiteWindowRetainedShape_exteriorFibre
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (hp : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset f (fun i l => (legs i l).1))
    (keep : Fin m ≃ Σ i, Fin (src i))
    (hkeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩))
    (Q : Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree) ≃ Σ i, Fin (f i))
    (hRole : ∀ l, blockKind (K.pick.symm (Q l)) = blockKind l)
    (hQb : StrictMono (fun i => jetKernelOneStepInputEnum f (Q (.inl i))))
    (hQw : StrictMono (fun i => jetKernelOneStepInputEnum f (Q (.inr (.inl i))))) :
    ∃! p : Equiv.Perm (Fin K.degree),
      Q = (finiteWindowRetainedShape hf hp legs K keep hkeep p).pick := by
  let d (p : Equiv.Perm (Fin K.degree)) := finiteWindowRetainedShape hf hp legs K keep hkeep p
  let P : Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree) ≃ Σ i, Fin (f i) := (d 1).pick
  let b := (finiteWindowRetainedCutPerms K).1
  let w := (finiteWindowRetainedCutPerms K).2
  have hP : P = (blockPerm b w 1).trans K.pick := rfl
  have hRole' (l : Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree)) :
      blockKind (P.symm (Q l)) = blockKind l := by
    have h (a : Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree)) :
        blockKind (blockPerm b w 1 a) = blockKind a := by
      rcases a with a | a | a <;> rfl
    rw [← h (P.symm (Q l))]
    have hh : blockPerm b w 1 (P.symm (Q l)) = K.pick.symm (Q l) := by
      apply K.pick.injective
      change ((blockPerm b w 1).trans K.pick) (P.symm (Q l)) = _
      rw [← hP, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hh, hRole]
  obtain ⟨p, h, hu⟩ := finiteWindowOrderedCuts_exteriorFibre (jetKernelOneStepInputEnum f).toEmbedding
    P Q hRole' (d 1).black_ordered (d 1).white_ordered hQb hQw
  have hEq (p : Equiv.Perm (Fin K.degree)) :
      (blockPerm 1 1 p).trans P = (d p).pick := by
    apply Equiv.ext
    intro i
    rcases i with i | i | i <;> rfl
  refine ⟨p, h.trans (hEq p), fun j hj => ?_⟩
  exact hu j (hj.trans (hEq j).symm)

/-- Equality of the retained slot sets and the cut-colour conditions
suffice for the unique exterior permutation. -/
theorem finiteWindowRetainedShape_exteriorFibre_of_slots
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (hp : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset f (fun i l => (legs i l).1))
    (keep : Fin m ≃ Σ i, Fin (src i))
    (hkeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩))
    (Q : Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (legs (Q (.inl i)).1 (Q (.inl i)).2).1.2 = true)
    (hw : ∀ i, (legs (Q (.inr (.inl i))).1 (Q (.inr (.inl i))).2).1.2 = false)
    (hSlots : ∀ i l, l ∈ K.slots i ↔ blockKind (Q.symm ⟨i,l⟩) = 2)
    (hQb : StrictMono (fun i => jetKernelOneStepInputEnum f (Q (.inl i))))
    (hQw : StrictMono (fun i => jetKernelOneStepInputEnum f (Q (.inr (.inl i))))) :
    ∃! p : Equiv.Perm (Fin K.degree),
      Q = (finiteWindowRetainedShape hf hp legs K keep hkeep p).pick :=
  finiteWindowRetainedShape_exteriorFibre hf hp legs K keep hkeep Q
    (finiteWindowRetainedSubset_pick_roles K Q hb hw hSlots) hQb hQw

/-- The fixed retained-subset fibre of the selected occurrence picks.
The two fast cuts are ordered, while exterior slots carry their full
enumeration. -/
abbrev FiniteWindowRetainedPickFibre
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) :=
  {Q : Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree) ≃ Σ i, Fin (f i) //
    (∀ i, (β (Q (.inl i)).1 (Q (.inl i)).2).2 = true) ∧
    (∀ i, (β (Q (.inr (.inl i))).1 (Q (.inr (.inl i))).2).2 = false) ∧
    (∀ i l, l ∈ K.slots i ↔ blockKind (Q.symm ⟨i,l⟩) = 2) ∧
    StrictMono (fun i => jetKernelOneStepInputEnum f (Q (.inl i))) ∧
    StrictMono (fun i => jetKernelOneStepInputEnum f (Q (.inr (.inl i))))}

/-- Every selected pick over a fixed subset occurs once in the exterior
permutation sum. The output labels follow from the pick, and the
ordered source allocation remains fixed. -/
@[expose] noncomputable def finiteWindowRetainedPickFibreEquiv
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (hp : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset f (fun i l => (legs i l).1))
    (keep : Fin m ≃ Σ i, Fin (src i))
    (hkeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩)) :
    Equiv.Perm (Fin K.degree) ≃ FiniteWindowRetainedPickFibre K := by
  let d (p : Equiv.Perm (Fin K.degree)) := finiteWindowRetainedShape hf hp legs K keep hkeep p
  let b := (finiteWindowRetainedCutPerms K).1
  let w := (finiteWindowRetainedCutPerms K).2
  have hRole (p : Equiv.Perm (Fin K.degree)) (x : Σ i, Fin (f i)) :
      blockKind ((d p).pick.symm x) = blockKind (K.pick.symm x) := by
    let e := blockPerm b w p
    have h (y : Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree)) :
        blockKind (e y) = blockKind y := by
      rcases y with y | y | y <;> rfl
    change blockKind (e.symm (K.pick.symm x)) = _
    exact (h (e.symm (K.pick.symm x))).symm.trans (by rw [Equiv.apply_symm_apply])
  let pick (p : Equiv.Perm (Fin K.degree)) : FiniteWindowRetainedPickFibre K :=
    ⟨(d p).pick, (d p).black, (d p).white,
      fun i l => (finiteWindowRetainedSubset_mem_iff_external K i l).trans
        (congrArg (· = 2) (hRole p ⟨i,l⟩).symm).to_iff,
      (d p).black_ordered, (d p).white_ordered⟩
  have hInv (Q : FiniteWindowRetainedPickFibre K) :
      ∃! p : Equiv.Perm (Fin K.degree), Q.val = (d p).pick :=
    finiteWindowRetainedShape_exteriorFibre_of_slots hf hp legs K keep hkeep Q.val
      Q.property.1 Q.property.2.1 Q.property.2.2.1
      Q.property.2.2.2.1 Q.property.2.2.2.2
  refine Equiv.ofBijective pick ⟨?_, ?_⟩
  · intro p q e
    obtain ⟨t, _, ht⟩ := hInv (pick p)
    exact (ht p rfl).trans (ht q (congrArg Subtype.val e)).symm
  · intro Q
    obtain ⟨p, hp, _⟩ := hInv Q
    exact ⟨p, Subtype.ext hp.symm⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
