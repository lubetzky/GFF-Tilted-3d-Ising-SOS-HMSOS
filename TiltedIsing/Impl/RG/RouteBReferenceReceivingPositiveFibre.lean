-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRootedPositiveFibre
import TiltedIsing.Impl.Reference.W4MarkedRowIdentity

/-! # The rooted positive-order fibres on the ordinary and marked receiving sectors -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The two incoming sectors supply the tests for every positive
rooted order at a common receiving depth. -/
theorem routeB_receivingPositiveFibre_hasSum_of_sectorRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j r : ℕ) (hr : 0 < r) (t : Fin 2)
    {I : Fin 2 → Type} [∀ m, Countable (I m)] (L : NativePositionWordLabels I)
    (U : NativePositionWords L) (a : I 1 → ℂ) :
    let D := packet7C3SelectedChart P i
    let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
    let α : Fin 2 → Fin 4 := ![jetBlackLabel t, jetWhiteLabel t]
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
    let amp : ℂ := (Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let Y (l : I 1) :=
      (a l * (nativeDivisor D g j)⁻¹^(L.degree 1 l / 2)) •
        (U 1 l).map (fermionRestrict (L.degree 1 l) 1)
    ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
    ∀ {κ ρ σ c₁ cΓ : ℝ} (C : JetKernelTreeShellControl G κ σ c₁ cΓ)
      (J B : JetKernel D.shell.p), 0 < κ → 0 < ρ → J.FiniteAt κ ρ σ → B.FiniteAt κ ρ σ →
    J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
    B.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
    J.ReferenceFlavorNeutral → B.ReferenceFlavorNeutral →
    PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1) Y j
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J →
    PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0) (U 0) j
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) B →
    PlaneLabelSizeData D (L.degree 1) (L.directions 1) Y (2 * infraredScale D.shell j) →
    PlaneLabelSizeData D (L.degree 0) (L.directions 0) (U 0) (2 * infraredScale D.shell j) →
    (∀ l, PlaneFlavourNeutral D (L.colors 1 l) ∨ Y l = 0) →
    (∀ l, PlaneFlavourNeutral D (L.colors 0 l) ∨ U 0 l = 0) →
    (∀ m l k, (L.directions m l k).length ≤ 2) →
    ∀ η : ℝ, 0 < η → (∀ m l, (∫⁻ x, referencePlanar_steinerWeight η (((2 : ℝ)^j)⁻¹ • x) ∂(U m l).variation) < ⊤) →
    Summable (fun p => routeBRootedPositiveTest L U D g w j r amp (fun z => ‖a p.1 * z‖) p) →
    HasSum (fun p => (-(nativeDivisor D g (j+1) * a p.1)) * routeBRootedPositiveTest L U D g w j r amp id p)
      ((r.factorial : ℂ)⁻¹ * wickFibreValue G (markedKernel J B) α 0 r) := by
  intro D G α w amp Y hz hd κ ρ σ c₁ cΓ C J B hκ hρ hJ hB hSuppJ hSuppB hNeuJ hNeuB
    hInvJ hInvB hSizeJ hSizeB hFlavorJ hFlavorB hDirs η hη hMass hAbs
  have hMap (l : I 0) : (U 0 l).map (fermionRestrict (L.degree 0 l) 0) = U 0 l :=
    VectorMeasure.map_fermionRestrict_zero (U 0 l)
  refine routeB_rootedPositiveFibre_hasSum_of_matchedRows P i g j r hr t L U a hz hd C J B
    hκ hρ (Fin.cases hJ fun _ => hB) (Fin.cases hSuppJ fun _ => hSuppB) (Fin.cases hNeuJ fun _ => hNeuB)
    ?_ ?_ ?_ hDirs η hη hMass hAbs
  · intro v
    refine Fin.cases hInvJ (fun k => ?_) v
    change PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0)
      (fun l => ((1 : ℂ) * (1 : ℂ)^(L.degree 0 l / 2)) •
        (U 0 l).map (fermionRestrict (L.degree 0 l) 0))
      j (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) B
    simpa only [one_pow, mul_one, one_smul, hMap] using hInvB
  · intro v
    refine Fin.cases hSizeJ (fun k => ?_) v
    change PlaneLabelSizeData D (L.degree 0) (L.directions 0)
      (fun l => ((1 : ℂ) * (1 : ℂ)^(L.degree 0 l / 2)) •
        (U 0 l).map (fermionRestrict (L.degree 0 l) 0)) (2 * infraredScale D.shell j)
    simpa only [one_pow, mul_one, one_smul, hMap] using hSizeB
  · intro v
    refine Fin.cases hFlavorJ (fun k => ?_) v
    change ∀ l, PlaneFlavourNeutral D (L.colors 0 l) ∨
      ((1 : ℂ) * (1 : ℂ)^(L.degree 0 l / 2)) •
        (U 0 l).map (fermionRestrict (L.degree 0 l) 0) = 0
    simpa only [one_pow, mul_one, one_smul, hMap] using hFlavorB

end TiltedIsing.Impl.Reference.Packet7R1
