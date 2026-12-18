-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedDivisor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGrowth
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- A larger degree weight pays for the boosted receiving estimate on
the full scalar interval supplied by the matched trajectory. -/
theorem nativeState_degreeReserves_of_matched_of_wideDegree
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    {cg ρ : ℝ} (hρ : 0 < ρ) (hWeight : 50 * Real.sqrt cg ≤ ρ) (j : ℕ) :
    let ζ := T.prescription.normalization j
    ζ ≠ 0 ∧
      (5 / 4 : ℝ) * (1 / Real.sqrt 2) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 ∧
      (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 ∧
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1 := by
  intro ζ
  obtain ⟨_, _, hRatios⟩ := hM.ratios
  have hRatio := (hRatios (j + 1)).2.2.1
  rw [(hRatios (j + 1)).1] at hRatio
  have hNear : ‖ζ - 1‖ < 1 / 96 := by
    change ‖T.prescription.normalization j - 1‖ < _
    rw [T.prescription_normalization_eq, add_sub_cancel_left]
    exact hRatio
  have hNorm : 95 / 96 ≤ ‖ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one, norm_sub_rev (1 : ℂ) ζ] at h
    linarith
  have hζ : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hNorm
    norm_num at hNorm
  have hCut {v : ℝ} (hv : 95 / 96 ≤ v) : 1 / Real.sqrt (2 * v) ≤ 18 / 25 := by
    have hr : (25 / 18 : ℝ) ≤ Real.sqrt (2 * v) := by
      rw [← Real.sqrt_sq (by norm_num : 0 ≤ (25 / 18 : ℝ))]
      apply Real.sqrt_le_sqrt
      linarith
    exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hr)).mpr (by linarith)
  have hOne : 1 / Real.sqrt 2 ≤ 18 / 25 := by
    simpa only [mul_one] using hCut (v := 1) (by norm_num)
  have hZ := hCut hNorm
  have hW : Real.sqrt cg / ρ ≤ 1 / 50 := (div_le_iff₀ hρ).mpr (by linarith)
  exact ⟨hζ, by linarith, by linarith, by linarith⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
