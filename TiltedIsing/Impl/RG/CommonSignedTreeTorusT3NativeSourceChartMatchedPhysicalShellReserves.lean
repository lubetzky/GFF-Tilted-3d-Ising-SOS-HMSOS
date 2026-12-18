-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedDivisor
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps
public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import TiltedIsing.Impl.Transfer.LastModeMovingF54ShellReserve

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Weak51 Transfer

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The matched outgoing ratio supplies the regular-shell reserves. The
centered scalar series uses the unit divisor at the physical Gram cost.
The ordinary sampled calculus may use a larger Gram constant. -/
theorem nativeState_stoppedShellReserves_of_coldMatch_of_gramCost_le
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    (C : JetFlowConstants) {H I lo cPlanar : ℝ}
    (hCost : lastMode_physicalShellGramCost H I lo C.c₁ cPlanar ≤ C.cΓ)
    {κ ρ B r : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ)
    (hZ : T.normalization.Z = M.referenceNormalization) (hB : M.UniformBounds B r)
    (hCold : B * M.dBeta ^ 2 ≤ 1 / 192) (J : ℕ)
    (hShell : ∀ j < J, SourceRGShellBounds T.native j C.κ C.c₁ cPlanar (T.shells j)) :
    let cg := lastMode_physicalShellGramCost H I lo C.c₁ cPlanar
    let ζ := PhysicalT2BulkHistory.divisor (movingNativeChart T.outer) T.compensated
    ((5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖(1 : ℂ)‖)) +
        4 * ((5 / 4 : ℝ) * (Real.sqrt cg / C.ρ)) ≤ 1) ∧
    ∀ j < J, SourceRGShellBounds T.native j C.κ C.c₁ C.cΓ (T.shells j) ∧
      |T.normalization.z (j + 1)| ≤ 1 / 192 ∧ ζ j ≠ 0 ∧ ‖ζ j - 1‖ ≤ 1 / 192 ∧
      (2 * ‖ζ j‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cPlanar / C.ρ) ≤ 1 ∧
      (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) +
        4 * ((5 / 4 : ℝ) * (Real.sqrt cg / C.ρ)) ≤ 1 := by
  intro cg ζ
  have hPlanar : cPlanar ≤ cg := le_max_left _ _
  refine ⟨(lastMode_sampledShell_degreeReserve_of_f54 C hCost 1 (by simp)).2, ?_⟩
  intro j hj
  have hz := (T.scalar_cap_of_matched M hZ hB (j + 1)).trans hCold
  obtain ⟨hNZ, hNear, hDegree, hBoost⟩ :=
    T.nativeState_degreeReserves_of_smallRatio hM C hCost j hz
  have hρ : 0 ≤ C.ρ := zero_le_one.trans C.rho_ge_one
  have hDegree' : (2 * ‖ζ j‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cPlanar / C.ρ) ≤ 1 :=
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hPlanar.trans hCost)) hρ) (show (0 : ℝ) ≤ 4 by norm_num)) _).trans hDegree
  exact ⟨lastMode_sourceShellBounds_raiseGram (hPlanar.trans hCost) (hShell j hj), hz,
    hNZ, hNear, hDegree', hBoost⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
