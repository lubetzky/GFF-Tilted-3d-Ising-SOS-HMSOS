-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocatedPreparedLoop
public import TiltedIsing.Impl.RG.RouteBReferenceProjectedChildFactorial

/-! # The allocated conserved loop on unprojected receiver actions -/

public section

open Classical MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- In the conserved allocated loop, the incoming normalized alternating pushforwards
supply the ordinary unprojected receiver actions. The field factorials cancel at each
child. The remaining source factorials and the physical factors stay outside the integral. -/
theorem routeBAllocatedPreparedLoop_eq_receiverActions
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (B : SelectedPlaneWords)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (owner : Fin m → Fin (r+1))
    (σ : Equiv.Perm (Fin d.pairs)) (ω : Fin d.pairs → Fin 2)
    (hc : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) :
    let A : GaussianOccurrenceFamily (Fin (r+1)) (d.pairs+d.pairs+d.external) := d.family
    let f v := (A.words v).length
    let n v := (item5AllocationSlots owner v).length
    let c v (k : Fin (n v)) := col ((item5AllocationSlotsEquiv owner v) k).val
    let labels v := routedSlotLabels σ ω α ∘ (A.words v).get
    let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
    let a v := A.wickCenterCharges σ D.shell.p ω α u v +
      referenceWickCenterMomentum (∑ l, if owner l = v then η l else 0)
    let U : SelectedPlaneWords := fun f n β col =>
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
          (fun x => x ∘ Sum.map π.symm id)
    (∀ v β, IsFiniteMeasure (B (f v) (n v) β (c v)).variation) →
    routeBAllocatedPreparedLoop D z j U d owner σ ω hc α u η col =
      (σ.sign : ℂ) * (∏ v, (packet7C3SeedPhysicalFactor D (f v) : ℂ) / ((n v).factorial : ℂ)) *
        ∫ k : {e : Fin d.pairs // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
          (∏ e, criticalComplexShells D z true j (ω e) (t e)) * ∏ v,
            if d.mask v (fun l => (labels v l, JetMultiIndex.zero)) ∧
              (∑ l, referenceFlavorCharge (labels v l)) = 0 then
              let p := routedSlotMomenta σ t u ∘ (A.words v).get
              receiverAction D B (c v) (planeColourOfLabel D ∘ labels v)
                (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (labels v l) • p l))
                  (fun k => referenceWickCenterMomentum (η ((item5AllocationSlotsEquiv owner v) k).val)))
            else 0 := by
  intro A f n c labels G a U hFin
  unfold routeBAllocatedPreparedLoop
  conv_rhs => rw [mul_assoc, ← integral_const_mul]
  apply congrArg ((σ.sign : ℂ) * ·)
  apply integral_congr_ae
  filter_upwards with k
  dsimp only
  let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
  let p v := routedSlotMomenta σ t u ∘ (A.words v).get
  let μ v : Slots (f v) (n v) → Plane :=
    Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (labels v l) • p v l))
      (fun l => referenceWickCenterMomentum (η ((item5AllocationSlotsEquiv owner v) l).val))
  let W v := (packet7C3SeedPhysicalFactor D (f v) : ℂ) / ((n v).factorial : ℂ)
  let ok v := d.mask v (fun l => (labels v l, JetMultiIndex.zero)) ∧
    (∑ l, referenceFlavorCharge (labels v l)) = 0
  let read v := receiverAction D B (c v) (planeColourOfLabel D ∘ labels v) (μ v)
  change (∏ e, criticalComplexShells D z true j (ω e) (t e)) * (∏ v, if ok v then _ else 0) =
    (∏ v, W v) * ((∏ e, criticalComplexShells D z true j (ω e) (t e)) *
      ∏ v, if ok v then read v else 0)
  conv_rhs => rw [mul_left_comm, ← Finset.prod_mul_distrib]
  apply congrArg ((∏ e, criticalComplexShells D z true j (ω e) (t e)) * ·)
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h : ok v
  · rw [ite_eq_left h, ite_eq_left h]
    exact routeB_projectedChildFactorial_cancel D B (c v) (labels v) (μ v) (hFin v)
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
