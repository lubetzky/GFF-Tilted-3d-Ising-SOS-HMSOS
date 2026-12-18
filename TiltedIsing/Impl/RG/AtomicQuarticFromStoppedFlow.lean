-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow

public section

namespace TiltedIsing.Impl.RG.P188

open Filter

/-- The uniform causal flow bounds control the quartic limit of the same selected run. -/
theorem quarticLimit_along_of_uniformFlowBounds
    {F : Weak51.Family} {W : CoefficientRgCompactLiquidWeightSet} {support : Pos}
    (S : Selection F W support) {B r : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hFlow : Along S fun d T =>
      ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
        flow.UniformBounds B r ∧ flow.dBeta ≤ d ∧ T.history = flow.flow.history) :
    Along S fun d T => |T.quarticLimit| ≤ (2 * B) * d := by
  filter_upwards [hFlow] with β hβ
  intro hStop ξ i sites
  let T := run S β hStop ξ i sites
  obtain ⟨κ, ρ, flow, hBounds, hSize, hHistory⟩ := hβ hStop ξ i sites
  have hLimit := hBounds.2.2.1
  have hBudget : 0 ≤ B * flow.dBeta := (abs_nonneg _).trans hLimit
  change |T.quarticLimit| ≤ _
  refine le_of_tendsto T.quarticLimit_tendsto.abs (Eventually.of_forall fun j => ?_)
  have hDecay : ((2 : ℝ) ^ (-r)) ^ j ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hr)).le
  have hStep := (hBounds.2.1 j).trans (mul_le_of_le_one_right hBudget hDecay)
  have hQuad : 0 ≤ criticalFlowQuadraticCoefficientNorm (flow.flow.history.q j) :=
    (norm_nonneg _).trans (le_max_left _ _)
  rw [hHistory]
  calc
    _ ≤ |flow.flow.history.lambda j - flow.flow.lambdaLimit| + |flow.flow.lambdaLimit| := by
      simpa only [sub_add_cancel] using
        abs_add_le (flow.flow.history.lambda j - flow.flow.lambdaLimit) flow.flow.lambdaLimit
    _ ≤ 2 * (B * flow.dBeta) := by
      linarith [abs_nonneg (flow.flow.history.lambda (j + 1) - flow.flow.history.lambda j)]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSize hB.le) (by norm_num)

end TiltedIsing.Impl.RG.P188
