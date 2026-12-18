-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3FirstStepMember
public import TiltedIsing.Impl.RG.CriticalFlowSampledCausalBeta

/-! # The production recursion on the compensated C3 endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)

/-- The full-scale C3 family supplies the profile used both in the dressing
and in the production annuli. -/
theorem C3FirstStepMember.outerProfile
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : C3FirstStepMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) :
    (P.O i y).shell.chi = unitProfile := by
  funext q
  rw [(P.chart i y).2.2.2.2.2 q]
  change (P.source i).toDressedDispersionSourceData.chart.chi q = _
  rw [P.source_eq]
  rfl

/-- The prescribed production recursion starts at the compensated
interaction. Its first integration uses the full C3 annulus, with the
outgoing divisor from the canonical normalization of the same history. -/
theorem physicalPacketFive_c3ProductionRecursion
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = unitProfile)
    (U : JetKernel D.shell.p) (y : PhysicalChartParameter) (H : SourceCriticalHistory) :
    let V := coefficientRgCompensatedInitialInteraction U D.shell.dStar.val y
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let A := sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))
    let g := criticalCausalShells Dh (movingNativeCorrectionSymbol D) R.z R.Z false
    let P := criticalOuterHistory A
    coefficientRgSampledIntegratedKernel D g P V 0 = V ∧
    g 0 = movingNativeCorrectionSymbol D ∧
    (∀ j, coefficientRgSampledIntegratedKernel D g P V (j + 1) =
      (sourceRGGaussianStep D g j (sourceRGSampledSourceFreeInput D g P V j)).normalize
        (1 + (R.z (j + 1) : ℂ))) ∧
    ∀ j, let B := (coefficientRgSampledIntegratedKernel D g P V (j + 1)).localReadout
              (infraredScale Dh.shell (j + 1))
          let a := A.localCoefficients j
          sourceSampledCausalCriticalBeta D V H j =
            ⟨fun w => B.nu w - 2 * a.nu w,
              fun w i => B.slope w i - a.slope w i -
                (R.z (j + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) /
                  (1 + (R.z (j + 1) : ℂ)),
              B.quartic - a.quartic⟩ := by
  intro V Dh R A g P
  have hAnnulus : movingNativeCorrectionSymbol D =
      criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false := by
    funext i q
    exact movingNativeCorrection_eq_criticalMatchingShell_of_C3 D hχ i q
  refine ⟨rfl, rfl, fun j => coefficientRgSampledIntegratedKernel_succ D g P V j, ?_⟩
  intro j B a
  have hg : g =
      criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
        R.z R.Z false := congrArg (fun initial => criticalCausalShells Dh initial R.z R.Z false) hAnnulus
  dsimp only [B]
  rw [hg]
  rfl

end TiltedIsing.Impl.RG.Packet3
