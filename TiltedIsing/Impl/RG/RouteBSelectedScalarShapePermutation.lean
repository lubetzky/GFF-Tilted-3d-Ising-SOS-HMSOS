-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedShape

/-! # Local field permutations of a scalar occurrence shape -/

public section

open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The two sorting permutations after transporting the local field slots. -/
@[expose] noncomputable def SelectedPlaneShape.scalarFieldCutSorts
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) :
    Equiv.Perm (Fin s.q) × Equiv.Perm (Fin s.q) :=
  let pick := s.pick.trans (Equiv.sigmaCongrRight π)
  let slot := jetKernelOneStepInputEnum s.fields ∘ pick
  (finiteWindowOrderCut (fun i => slot (.inl i))
    ((jetKernelOneStepInputEnum s.fields).injective.comp
      (pick.injective.comp Sum.inl_injective)),
   finiteWindowOrderCut (fun i => slot (.inr (.inl i)))
    ((jetKernelOneStepInputEnum s.fields).injective.comp
      (pick.injective.comp (Sum.inr_injective.comp Sum.inl_injective))))

/-- Transport the field slots of a scalar occurrence and sort its black and white
lists in the new order. The source allocation stays in its original order. -/
@[expose] noncomputable def SelectedPlaneShape.permuteScalarFields
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) :
    SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) := by
  let transport := Equiv.sigmaCongrRight π
  let pick := s.pick.trans transport
  let b := (s.scalarFieldCutSorts π).1
  let w := (s.scalarFieldCutSorts π).2
  refine { s with
    legs := fun v i => s.legs v ((π v).symm i)
    pick := relabelPick pick b w 1
    black := ?_
    white := ?_
    black_ordered := ?_
    white_ordered := ?_
    output := fun i => i.elim0 }
  · intro i
    let k := s.pick (.inl (b i))
    change (s.legs (transport.symm (transport k)).1 (transport.symm (transport k)).2).1.2 = true
    rw [Equiv.symm_apply_apply]
    exact s.black (b i)
  · intro i
    let k := s.pick (.inr (.inl (w i)))
    change (s.legs (transport.symm (transport k)).1 (transport.symm (transport k)).2).1.2 = false
    rw [Equiv.symm_apply_apply]
    exact s.white (w i)
  · change StrictMono ((fun i => jetKernelOneStepInputEnum s.fields (pick (.inl i))) ∘ b)
    exact finiteWindowOrderCut_strictMono _ _
  · change StrictMono ((fun i => jetKernelOneStepInputEnum s.fields (pick (.inr (.inl i)))) ∘ w)
    exact finiteWindowOrderCut_strictMono _ _

/-- The permutation at each vertex and the two sorting permutations account
for every transported fast slot. The ordered source slots are independent
of the sorting permutations. -/
theorem SelectedPlaneShape.permuteScalarFields_fastSlots
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) :
    let t := s.permuteScalarFields π
    ∃ b w : Equiv.Perm (Fin s.q),
      (∀ i, t.pick (.inl i) = Equiv.sigmaCongrRight π (s.pick (.inl (b i)))) ∧
      (∀ i, t.pick (.inr (.inl i)) = Equiv.sigmaCongrRight π (s.pick (.inr (.inl (w i))))) ∧
      t.sourceSlots = s.sourceSlots := by
  exact ⟨(s.scalarFieldCutSorts π).1, (s.scalarFieldCutSorts π).2,
    fun _ => rfl, fun _ => rfl, rfl⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
