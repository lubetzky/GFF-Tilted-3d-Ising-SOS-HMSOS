-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialExteriorFourier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSignedMember
import TiltedIsing.Impl.RG.DressedDispersionShellDerivation
import Mathlib.Tactic

/-! # Bare phase at the two actual Fermi points of a selected member -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Weak51 Packet3

local instance packet8BarePhaseOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem cutoff_at_moving_center
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (ω : Fin 2) :
    physicalDispersionCutoff (sourceFastSetup (P.fast i) y)
      (movingFirstStepFermiPoints (P.fast i) y ω) ≠ 0 := by
  let Q := sourceFastSetup (P.fast i) y
  have hNonneg (z : ℝ × ℝ) : 0 ≤ physicalDispersionAdaptedCutoff Q z := by
    change 0 ≤ honeycombShellCutoff _
    exact Real.smoothTransition.nonneg _
  have hOne : physicalDispersionAdaptedCutoff Q 0 = 1 := by
    have h := (P.fast i).toSmall.plusCutoff_one_nearCenter
      ((P.fast i).toSmall.sourceParameter y) (0, 0)
    have hb : 0 < (dressedSourceChartControl (P.fast i).toSmall.source).matrixBound :=
      (dressedSourceChartControl (P.fast i).toSmall.source).matrixBound_pos
    have hs := (P.fast i).toSmall.s₀.property
    exact h (by simp [momentumNorm]; positivity)
  have hSelf (k : ℝ × ℝ) : physicalTorusChartDifference k k = 0 := by
    simpa using physicalTorusChartDifference_add_interior_shell k 0
      (by simpa using neg_lt_zero.mpr Real.pi_pos) (by simpa using Real.pi_pos)
      (by simpa using neg_lt_zero.mpr Real.pi_pos) (by simpa using Real.pi_pos)
  let c (j : Fin 2) := movingFirstStepFermiPoints (P.fast i) y j
  change physicalDispersionAdaptedCutoff Q (physicalTorusChartDifference (c ω) (c 0)) +
    physicalDispersionAdaptedCutoff Q (physicalTorusChartDifference (c ω) (c 1)) ≠ 0
  rcases (show ω = 0 ∨ ω = 1 by omega) with rfl | rfl
  · rw [hSelf, hOne]
    exact ne_of_gt (by linarith [hNonneg (physicalTorusChartDifference (c 0) (c 1))])
  · rw [hSelf, hOne]
    exact ne_of_gt (by linarith [hNonneg (physicalTorusChartDifference (c 1) (c 0))])

/-- The signed bare member readout has both exterior multipliers equal to
one. The phase is evaluated using the Fermi points retained by the native
chart. -/
theorem Packet8NativeTrajectoryAt.bareOriginDensity_eq
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (r : Fin 3) (ω : Fin 2) :
    let P := T.packetOne
    let E := hmsosSampledPlanarSourceEdge (0, r)
    let U := movingFirstStepBareSingleEdge (F.D.slice β) β (x, y) (P.K T.weight) T.parameter
      P.packingSize (P.packing T.weight) T.sites E
    let p := T.native.shell.p ω
    let k := WithLp.toLp 2 ![p.1, p.2]
    sourceRGRawBilinearReadout
      (coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel U T.outer.shell.p)) ω ω =
      (coefficientRgLiquidEdgeWeight w r : ℂ) * Complex.exp (Complex.I *
        (Height.heightTestAngle (packet8ModeMomentum k) (honeycombNeighborCoord (0, 0) r) : ℂ)) := by
  intro P E U p k
  let i := T.weight
  have hProfile z : (P.K i).externalMultiplier T.parameter z =
      firstStepFamilyPeriodicExternal (P.K i).weights firstParametersProfile.toFun (2 * P.C.scale) z := by
    rw [P.external_eq, P.weight_eq]
  have hPoints : T.outer.shell.p = movingFirstStepFermiPoints (P.fast i) T.parameter :=
    (P.chart i T.parameter).2.1
  have hPlateau (t : Fin 2) : (P.K i).externalMultiplier T.parameter (T.outer.shell.p t) = 1 := by
    rw [hPoints, hProfile, P.weight_eq, P.scale_eq]
    have h := physicalT3_nativeExteriorPlateau_on_member P i T.parameter _
      (cutoff_at_moving_center P i T.parameter t)
    rw [P.cut_eq, P.profile_eq] at h
    exact h
  have hMinus : (P.K i).externalMultiplier T.parameter (-T.outer.shell.p ω) = 1 := by
    have hNeg : T.outer.shell.p 1 = -T.outer.shell.p 0 := by
      rw [hPoints]
      exact movingFirstStepFermiPoints_neg (P.fast i) T.parameter
    rcases (show ω = 0 ∨ ω = 1 by omega) with rfl | rfl
    · rw [← hNeg]
      exact hPlateau 1
    · rw [hNeg, neg_neg]
      exact hPlateau 0
  have h := movingFirstStepBareSingleEdge_origin_bilinearReadout (F.D.slice β) β (x, y)
    (P.K i) T.parameter P.packingSize (P.packing i) T.sites r T.outer.shell.p ω
    firstParametersProfile hProfile (hPlateau ω) hMinus
  have hEdge : rgPlanarBerezinEdgeCoefficient (P.K i).weights (fun _ => 1) E.val =
      (coefficientRgLiquidEdgeWeight w r : ℂ) := by
    change rgPlanarBerezinEdgeCoefficient (P.K i).weights (fun _ => 1)
      (blackVertex (0, 0), whiteVertex (honeycombNeighborCoord (0, 0) r)) = _
    rw [rgPlanarBerezinEdgeCoefficient, edgeOrientation_blackNeighbor, mul_one,
      P.weight_eq, T.weight_eq]
    fin_cases r <;> rfl
  change sourceRGRawBilinearReadout
    (coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel U T.outer.shell.p)) ω ω =
      rgPlanarBerezinEdgeCoefficient (P.K i).weights (fun _ => 1) E.val *
        Complex.exp (Complex.I * (Height.heightTestAngle (packet8ModeMomentum k)
          (honeycombNeighborCoord (0, 0) r) : ℂ)) at h
  rw [hEdge] at h
  exact h

end TiltedIsing.Impl.RG
