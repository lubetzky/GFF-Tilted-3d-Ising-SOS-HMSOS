-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeCarrySeries

/-! # Native untrimmed read of the full generated conserved series -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- On the selected chart, interchange the generated conserved cut sum
with the native carry and contracted families at their common spatial price. -/
theorem packet9RouteB_conservedCutSum_hasSum_native_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℝ) (j : ℕ) (κ a : ℝ), 0 < κ → κ ≤ κ₀ → 0 < a →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      ∀ {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
        (Y : NativePositionWords L) (U : SelectedPlaneWords)
        (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
        {f : ℕ} (_he : Even f) (_hf : 0 < f) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane),
      (∑ k, μ k) = 0 →
      let tag := nativePositionGroupedWordIndex L hd
      let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
        cast (congrArg (fun y : SelectedScalarInputWord => VM y.1.val 0) t.property) (Y 0 t.val)
      let Q := Σ r : ℕ, Σ t : Fin (r+1) → I 0, ContractedCut (tag ∘ t)
      let K (x : Q) := finiteWindowGroupedCut (tag ∘ x.2.1) x.2.2.val
      let d (x : Q) (k : Fin (x.1+1)) := L.directions 0 (x.2.1 k)
      let A (x : Q) := (K x).coefficient (nativePositionShellGeometryP D g j) 0 (d x)
        (noSource x.1) (fun k => Y 0 (x.2.1 k)) (fun _ => 1) ((x.1+1 : ℂ)⁻¹)
      (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
      (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
      nativeJetPlaneFamilyMass (fun x => (K x).degree) κ a R R (fun x => (K x).directions (d x)) A < ⊤ →
      (∀ (β : ReceiverLegs f) a b, Integrable (fun x => ‖x a - x b‖) (U f 0 β Fin.elim0).variation) →
      ∀ z, HasSum (fun q : {q : Σ r, FiniteWindowGroupedCutIndex r //
          (finiteWindowGroupedCut q.2.1 q.2.2).degree = f} =>
        packet9RouteB_ordinaryCutRemainder D g j U q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ)) z →
      HasSum (Sum.elim
        (fun t : I 0 => packet9RouteB_retainedCutReceiver D α μ (tag t).2 (L.directions 0 t) (Y 0 t))
        (fun q : Q => packet9RouteB_nativeParentCutReceiver L Y hd D g j α μ q.2.1 q.2.2)) z := by
  obtain ⟨κ₀,hκ₀,H⟩ := packet9RouteB_contractedReceiver_hasSum_native P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ a hκ hCap ha D R hz I _ L Y U hd f he hf α μ hμ tag x Q K d A hFibre hSet hMass hm z hRead
  have hR : 0 < R := by dsimp [R]; positivity
  have hCarry := packet9RouteB_nativeCarryReceiver_hasSum L Y hd D U he hf α μ R κ hR hκ hFibre hSet
  have hContracted := H i g j κ a hκ hCap ha hz L Y U hd hf α μ hFibre hSet hMass _
    (packet9RouteB_conservedCutSum_split D g j U he hf α μ hμ hm z hRead)
  let C (t : I 0) := packet9RouteB_retainedCutReceiver D α μ (tag t).2 (L.directions 0 t) (Y 0 t)
  let N (q : Q) := packet9RouteB_nativeParentCutReceiver L Y hd D g j α μ q.2.1 q.2.2
  change HasSum (Sum.elim C N) z
  simpa only [add_comm _ (z - _), sub_add_cancel] using
    (HasSum.sum (f := Sum.elim C N) hCarry hContracted)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
