-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocatedReceiverLoop
import TiltedIsing.Impl.RG.RouteBReferenceRetainedDatumWeight
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import Mathlib.Tactic.Ring

/-! # The normalized lattice summand at one conserved retained matching -/

public section

open scoped BigOperators
open Classical MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The full allocated weight times the prepared lattice loop equals the loop of
unprojected, ordered receiver actions. The only child factorials left are the local
permutation averages. The signs here precede reversal of the fast lines. -/
theorem routeB_weightedAllocatedPreparedLoop_eq_receiverActions
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (B : SelectedPlaneWords)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (owner : Fin m → Fin (r+1))
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs)) (ω : Fin d.pairs → Fin 2)
    (hc : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3) :
    let A := d.family
    let n v := (item5AllocationSlots owner v).length
    let labels v := routedSlotLabels σ ω (α ∘ π) ∘ (A.words v).get
    let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
    let a v := A.wickCenterCharges σ D.shell.p ω (α ∘ π) (u ∘ π) v +
      referenceWickCenterMomentum (∑ l, if owner l = v then η l else 0)
    let U : SelectedPlaneWords := fun f n β c =>
      ∑ τ : Equiv.Perm (Fin f), ((τ.sign : ℂ) / (f.factorial : ℂ)) •
        (B f n (fun l => (((β (τ l)).1.1, !(β (τ l)).1.2), (β (τ l)).2)) c).map
          (fun x => x ∘ Sum.map τ.symm id)
    let C := (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
      (∏ v, ((n v).factorial : ℂ)) *
      (((d.external.factorial : ℂ)⁻¹ * (π.sign : ℂ)) * (jetKernelOneStepDatumNormalization A * A.wickSign))
    C * routeBAllocatedPreparedLoop D z j U d owner σ ω hc (α ∘ π) (u ∘ π) η col =
      (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
        (∏ v, ((A.words v).length.factorial : ℂ)⁻¹) *
        ((packet7C3SeedPhysicalFactor D d.external : ℂ) *
          (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
            ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ d.pairs))) *
        (A.wickSign * (σ.sign : ℂ) * (π.sign : ℂ)) *
        ∫ k : {e : Fin d.pairs // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
          (∏ e, criticalComplexShells D z true j (ω e) (t e)) *
            ∏ v, if d.mask v (fun l => (labels v l, JetMultiIndex.zero)) ∧
                (∑ l, referenceFlavorCharge (labels v l)) = 0 then
              let p := routedSlotMomenta σ t (u ∘ π) ∘ (A.words v).get
              receiverAction D B (fun l => col ((item5AllocationSlotsEquiv owner v) l).val)
                (planeColourOfLabel D ∘ labels v)
                (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (labels v l) • p l))
                  (fun l => referenceWickCenterMomentum (η ((item5AllocationSlotsEquiv owner v) l).val)))
            else 0 := by
  classical
  intro A n labels G a U C
  rw [routeBAllocatedPreparedLoop_eq_receiverActions D z j B d owner σ ω hc
    (α ∘ π) (u ∘ π) η col (fun _ _ => complexMeasure_isFiniteMeasure_variation _)]
  have hW :
      ((((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) * (∏ v, ((n v).factorial : ℂ)) *
          ((d.external.factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization A)) *
        (∏ v, (packet7C3SeedPhysicalFactor D (A.words v).length : ℂ) / ((n v).factorial : ℂ)) =
      (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) * (∏ v, ((A.words v).length.factorial : ℂ)⁻¹) *
        ((packet7C3SeedPhysicalFactor D d.external : ℂ) *
          (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
            ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ d.pairs))) :=
    routeB_allocatedReceiverWeight D (q := d.pairs) (f := d.external) A owner
  rw [← hW]
  dsimp only [C, n, A, labels, G, a]
  ring_nf
  congr 4
  all_goals exact Subsingleton.elim _ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
