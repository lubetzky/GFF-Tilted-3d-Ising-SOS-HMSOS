-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionSiteLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionSiteLimit

/-! # Exhaust the cutoff-zero correction on the physical native jet sections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology FirstSourceGaussianBanach

/-- On each fixed patch window, the native member's inverse reserves
give the inner exhaustion in the based cutoff-zero source scalar.
The fast covariance, physical exterior lift and compensator come from
one moving member. The source directions may occur with multiplicity. -/
theorem physicalT3_nativeUV_memberCorrectionTaylor_tendsto_of_reserves
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart F z O)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
    (hF : F.source.chart = kasteleynFamilyChart D.weights)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ C.scale)
    (hboundary : 2 * C.scale < firstIntegrationBoundaryScale D.weights)
    (hsep : 6 * C.scale < ‖liquidRootPlus D.weights - liquidRootMinus D.weights‖)
    (hprofile : ∀ k, D.externalMultiplier z k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2 * C.scale) k)
    (hfast : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (M : ℝ) (hM₀ : 0 ≤ M) (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup F z) O M)
    {n : ℕ} (s : Fin n → Pt) (m : Finset Pt → ℕ)
    (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x₀ : X) {q : ℕ}
    (v : Fin (q+1) → X) (Z : X → Algebra n)
    (hZ : AnalyticAt ℂ Z x₀) (hEven : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x)) :
    let P := sourceFastSetup F z
    let fast : Matrix (Fin n) (Fin n) ℂ := fun i k => D.covariance.kernel z (s i - s k)
    let full : Matrix (Fin n) (Fin n) ℂ := fun i k => physicalVacuumNativeLatticeRow F z O 0 (s i - s k)
    let B (V : Finset Pt) (i : Fin n) (x : V) :=
      (Real.sqrt C.scale : ℂ) * D.externalKernel z (s i - x.val)
    let W (V : Finset Pt) (i : Fin n) (x : V) :=
      (Real.sqrt C.scale : ℂ)⁻¹ * D.externalKernel z (x.val - s i)
    let b V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0 (B V)
    let w V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1 (W V)
    let J V := vacuumPlanarSpatial_windowCompensator P V (ix V)
    let g V := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V)
    let Y V x := finiteVolumeShellMoment fast LinearMap.id
      (firstStepGaussianLinearGeneratorMap (b V) (w V)) (Z x)
    let correction V x := gaussianCovarianceFunctional (g V)
      (IsNilpotent.exp (finiteVolumeConnectedInteraction ((grassmannScalarPart (m V) (Y V x))⁻¹ • Y V x)
        + bilinearForm (m V) (J V)))
    let read (f : X → ℂ) := ((q+1).factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ (q+1) (fun x => Complex.log (f x / f x₀)) x₀ v
    gaussianCovarianceFunctional fast (Z x₀) ≠ 0 →
    gaussianCovarianceFunctional full (Z x₀) ≠ 0 →
    Tendsto (fun V => read (correction V)) atTop
      (𝓝 (read (fun x => gaussianCovarianceFunctional full (Z x)) -
        read (fun x => gaussianCovarianceFunctional fast (Z x)))) := by
  intro P fast full B W b w J g Y correction read hOuter hFull
  obtain ⟨hDet,hSite⟩ := vacuumPlanarSpatial_sectionSite_tendsto_of_memberReserves
    F z O hO D hF hscale hboundary hsep hprofile hfast M hM₀ hM s m ix
  exact physicalT3_nativeUV_correctionTaylor_tendsto_of_absorbedSiteLimit
    atTop x₀ v m fast full b w g J Z hZ hEven
    (Eventually.of_forall fun V => hDet V 0) (hSite 0) hOuter hFull

end TiltedIsing.Impl.RG.Packet3
