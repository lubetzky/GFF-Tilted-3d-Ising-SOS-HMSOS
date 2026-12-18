-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Entry
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51

/-- The explicit support bound controls the inverse map for both the
physical chart and its native shell chart. A stopped selector can keep
this bound on the same constant used to choose the Gram reserve. -/
theorem s8Stopped_memberInverse_le_of_support
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) :
    let O := P.O i y
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    ‖A.A.symm.toContinuousLinearMap‖ ≤ 8 * support ∧
      ‖jetAdaptedMomentumInverse D‖ ≤ 16 * support := by
  intro O A D
  have hchart : O.A = dressedSourceAdaptedCoordinateEquiv (P.fast i).toSmall y := by
    apply ContinuousLinearEquiv.ext
    funext q
    rw [(P.chart i y).2.2.2.2.1 q]
    change physicalDispersionCoordinateMap
        (dressedDispersionSourceFamilySetup (P.fast i).toSmall.toSourceFamily
          ((P.fast i).toSmall.sourceParameter y)) q =
      dressedSourceAdaptedCoordinateMap (P.fast i).toSmall y q
    rw [show (P.fast i).toSmall.sourceParameter y = y from Subtype.ext rfl]
    simp [physicalDispersionCoordinateMap, dressedSourceAdaptedCoordinateMap,
      physicalDispersionLinearPlusCLM_apply]
  have hmatrix : (dressedSourceChartControl (P.fast i).source).matrixBound ≤ support :=
    (le_add_of_nonneg_right
      (dressedSourcePointEstimate (P.fast i).source).pointBound_pos.le).trans (P.support_eq i).le
  have hInverse : ‖O.A.symm.toContinuousLinearMap‖ ≤ 8 * support := by
    rw [hchart]
    refine (dressedSourceAdaptedCoordinateEquiv_inverse_norm_le _ _).trans ?_
    rw [dressedSourceAdaptedLinearLowerConstant, inv_inv]
    change 2 * (4 * (dressedSourceChartControl (P.fast i).source).matrixBound) ≤ 8 * support
    linarith only [hmatrix]
  refine ⟨hInverse, (jetAdaptedMomentumInverse_norm_le D).trans ?_⟩
  change 2 * ‖O.A.symm.toContinuousLinearMap‖ ≤ 16 * support
  linarith only [hInverse]

end TiltedIsing.Impl.RG.Packet3
