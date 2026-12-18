-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedShapeFibre
public import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import TiltedIsing.Impl.Reference.PositionTorusSubsetEngineering

/-! # The assigned-tree count for a retained Route B shape -/

public section

open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Sorting fast slots and permuting exterior slots leave the
assigned-tree bound at the actual local complement sizes. -/
theorem packet9RouteB_retainedShape_history_card_le
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (hp : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset f (fun i l => (legs i l).1))
    (keep : Fin m ≃ Σ i, Fin (src i))
    (hkeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩))
    (π : Equiv.Perm (Fin K.degree)) :
    Nat.card (PlaneContract.histories (finiteWindowRetainedShape hf hp legs K keep hkeep π)) ≤
      Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (K.slots i).card)) := by
  let d := finiteWindowRetainedShape hf hp legs K keep hkeep π
  let b := (finiteWindowRetainedCutPerms K).1
  let w := (finiteWindowRetainedCutPerms K).2
  let A := selectedPlaneOccurrenceFamily d
  have hA : A = relabelledFamily K.occurrences b w π :=
    finiteWindowRetainedShape_family_eq hf hp legs K keep hkeep π
  have hCapacity (i : Fin (r+1)) :
      Nat.card {v : Fin K.pairs ⊕ Fin K.pairs // Sum.elim A.blackVertex A.whiteVertex v = i} =
        f i - (K.slots i).card := by
    let E := Equiv.sumCongr b w
    have hE (v : Fin K.pairs ⊕ Fin K.pairs) :
        Sum.elim A.blackVertex A.whiteVertex v =
          Sum.elim K.occurrences.blackVertex K.occurrences.whiteVertex (E v) := by
      rw [hA]
      cases v with
      | inl l => exact relabelledFamily_blackVertex _ _ _ _ l
      | inr l => exact relabelledFamily_whiteVertex _ _ _ _ l
    let B : {v : Fin K.pairs ⊕ Fin K.pairs // Sum.elim A.blackVertex A.whiteVertex v = i} ≃
        {v : Fin K.pairs ⊕ Fin K.pairs //
          Sum.elim K.occurrences.blackVertex K.occurrences.whiteVertex v = i} :=
      E.subtypeEquiv fun v => Iff.of_eq (congrArg (· = i) (hE v))
    have h := Nat.card_congr B
    rw [h]
    let s := Classical.choice (centeredProjected_placement_exists K.slots)
    rw [← s.property.2]
    exact referenceUV_torusPlaced_capacity _ s.val K.balanced i
  have hCount := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
  change _ ≤ Nat.card (JetKernelOneStepAssignedWickTrees
    (fun i : Fin (r+1) => Nat.card {v : Fin K.pairs ⊕ Fin K.pairs //
      Sum.elim A.blackVertex A.whiteVertex v = i})) at hCount
  rw [funext hCapacity] at hCount
  exact hCount

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
