-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceiverSummability

/-! # The contracted ordinary receiver summed over all logarithmic orders -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A signed sum over grouped contracted cuts is also the signed sum
over the native ordered Wick tuples. The native pretrim mass justifies
collapsing the arity and parent sums at each fixed external field degree. -/
theorem packet9RouteB_contractedReceiver_hasSum_native
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℂ) (j : ℕ) (κ a : ℝ), 0 < κ → κ ≤ κ₀ → 0 < a →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      ∀ {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
        (Y : NativePositionWords L) (U : SelectedPlaneWords)
        (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
        {f : ℕ} (_hf : 0 < f) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane),
      let tag := nativePositionGroupedWordIndex L hd
      let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
        cast (congrArg (fun y : SelectedScalarInputWord => VM y.1.val 0) t.property) (Y 0 t.val)
      let Q := Σ r : ℕ, Σ t : Fin (r+1) → I 0, ContractedCut (tag ∘ t)
      let K (x : Q) := finiteWindowGroupedCut (tag ∘ x.2.1) x.2.2.val
      let e (x : Q) (k : Fin (x.1+1)) := L.directions 0 (x.2.1 k)
      let A (x : Q) := (K x).coefficient (nativePositionShellGeometryP D g j) 0 (e x)
        (noSource x.1) (fun k => Y 0 (x.2.1 k)) (fun _ => 1) ((x.1+1 : ℂ)⁻¹)
      let C {r : ℕ} := packet9RouteB_nativeParentCutReceiver L Y hd D g j α μ (r := r)
      let G {r : ℕ} (p : Fin (r+1) → SelectedScalarInputWord) (b : ContractedCut p) :=
        packet9RouteB_groupedParentCutReceiver D g j α μ p b
          (fun k => U (p k).1.val 0 (p k).2 Fin.elim0)
      (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
      (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
      nativeJetPlaneFamilyMass (fun x => (K x).degree) κ a R R (fun x => (K x).directions (e x)) A < ⊤ →
      ∀ z : ℂ, HasSum (fun q : Σ r : ℕ, Σ p : Fin (r+1) → SelectedScalarInputWord, ContractedCut p =>
        G q.2.1 q.2.2) z →
      HasSum (fun q : Σ r : ℕ, Σ t : Fin (r+1) → I 0, ContractedCut (tag ∘ t) => C q.2.1 q.2.2) z := by
  obtain ⟨κ₀,hκ₀,H⟩ := packet9RouteB_contractedReceiver_regroup P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ a hκ hCap ha D R hz I _ L Y U hd f hf α μ tag x Q K e A C G hFibre hSet hMass z hG
  have hR : 0 < R := by dsimp [R]; positivity
  have hC := packet9RouteB_nativeContractedReceiver_summable_of_mass L Y hd D g j hf α μ κ a R hκ ha hR hMass
  have hh (r : ℕ) :
      (∑' p : Fin (r+1) → SelectedScalarInputWord, ∑' b : ContractedCut p, G p b) =
        ∑' t : Fin (r+1) → I 0, ∑' b : ContractedCut (tag ∘ t), C t b :=
    H i g j κ hκ hCap hz L Y U hd r α μ hFibre hSet (hC.sigma_factor r)
  convert hC.hasSum using 1
  symm
  rw [← hG.tsum_eq, hC.tsum_sigma, hG.summable.tsum_sigma]
  refine tsum_congr (fun r => ?_)
  rw [(hC.sigma_factor r).tsum_sigma, (hG.summable.sigma_factor r).tsum_sigma]
  exact (hh r).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
