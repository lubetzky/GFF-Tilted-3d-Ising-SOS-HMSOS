-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVActiveReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVJetGrid

/-! # The planar symbol for the smooth shell-zero receiver -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Weak51
open scoped ContDiff

/-- The planar receiving multiplier with the actual UV jet divisor is smooth
and supported on the outer cutoff. Its geometric reserve concerns the divisor
on the plane, including the region outside the native projection. -/
theorem physicalT3_terminalUVSmoothMultiplier_contDiff_and_compactSupport_of_reserve
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup) (w : Fin 2)
    (hJet : ∀ q, ‖physicalT3NativeUVJetCorrection O P w q‖ ≤ 1 / 2) :
    let f (q : ℝ × ℝ) :=
      (adaptedInfraredCutoff O 0 q : ℂ) / (1 + physicalT3NativeUVJetCorrection O P w q)
    ContDiff ℝ ∞ f ∧ HasCompactSupport f := by
  intro f
  have hχ : ContDiff ℝ ∞ (adaptedInfraredCutoff O 0) :=
    O.shell.chi_gevreyTwo.1.comp (O.A.contDiff.comp (contDiff_id.const_smul _))
  have hden : ContDiff ℝ ∞ (fun q => 1 + physicalT3NativeUVJetCorrection O P w q) :=
    contDiff_const.add (physicalT3_nativeUVJetCorrection_contDiff O P w)
  have hNZ (q : ℝ × ℝ) : 1 + physicalT3NativeUVJetCorrection O P w q ≠ 0 := by
    intro h
    have he : physicalT3NativeUVJetCorrection O P w q = -1 := by
      simpa only [add_comm (1 : ℂ), add_sub_cancel_right, zero_sub] using
        congrArg (fun z : ℂ => z - 1) h
    have hb := hJet q
    rw [he, norm_neg, norm_one] at hb
    norm_num at hb
  constructor
  · have hχ' : ContDiff ℝ ∞ (fun q => (adaptedInfraredCutoff O 0 q : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hχ
    rw [contDiff_iff_contDiffAt]
    intro q
    have hinv : ContDiffAt ℂ ∞ (fun z : ℂ => z⁻¹)
        (1 + physicalT3NativeUVJetCorrection O P w q) := contDiffAt_inv ℂ (hNZ q)
    simpa only [f, div_eq_mul_inv, Function.comp_apply] using
      hχ'.contDiffAt.mul ((hinv.restrict_scalars ℝ).comp q hden.contDiffAt)
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ × ℝ) (2 * ‖O.A.symm.toContinuousLinearMap‖ * O.shell.dStar.val))
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    have hχ₀ := (lastMode_adaptedCutoff_bounds O 0 q).2.2 (by
      simpa only [infraredScale, pow_zero, div_one] using h)
    exact (Function.mem_support.mp hq) (by simp [f, hχ₀])

/-- The smooth diagonal in the terminal shell-zero test is obtained by
sampling the planar multiplier, with the same inverse normalization. -/
theorem physicalT3_terminalUVSmoothMultiplier_eq_grid_of_chart
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member)) (i : Fin G.modes) :
    let q := physicalT3NativeMomentum G (movingNativeChart O) i
    (adaptedInfraredCutoff O 0 q : ℂ) * (physicalTorusUVJetFactor G S O 0 i)⁻¹ =
      (adaptedInfraredCutoff O 0 q : ℂ) / (1 +
        physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) (G.grid i).1 q) := by
  intro q
  have hJet := physicalT3_nativeUVJetFactor_eq_planar_of_chart G S O hp hχ i
  change physicalTorusUVJetFactor G S O 0 i =
    1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) (G.grid i).1 q at hJet
  rw [hJet, div_eq_mul_inv]

end TiltedIsing.Impl.RG.Packet3
