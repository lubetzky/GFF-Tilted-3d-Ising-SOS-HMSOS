-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartPairing
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import Mathlib.Tactic

/-! # A circular sampler for the folded inner slow supports

The cell dual map multiplies Euclidean radii by `√2` from physical
to cell momentum. The (C.3) ball at the first output shell therefore
has radius `√2 π/3 < π/2`. The sampler uses that ball at both indices
zero and one and dilates dyadically thereafter. Its plateau is also at
least twice the common engineering scale.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG MeasureTheory
open scoped ENNReal

/-- A radius that contains (C.3) after folding and accommodates the
engineering scale of the common trim. Index zero uses the first slow ball. -/
noncomputable def chartCellSamplingRadius (D : InfraredShellData) (k : ℕ) : ℝ :=
  max (2 * infraredScale D k) (Real.sqrt 2 * (2 * Real.pi / 3) / (2 : ℝ) ^ max k 1)

theorem chartCellSamplingRadius_lt (D : InfraredShellData) (k : ℕ) :
    chartCellSamplingRadius D k < Real.pi / 2 := by
  apply max_lt
  · linarith [infraredScale_le_dStar D k, D.chart_radius]
  · have hpow : (2 : ℝ) ≤ 2 ^ max k 1 := by
      simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (le_max_right k 1))
    have hrt : Real.sqrt 2 < 3 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ max k 1)).mpr
    have h₁ := mul_lt_mul_of_pos_right hrt (by positivity : 0 < 2 * Real.pi / 3)
    have h₂ := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ Real.pi / 2)
    linarith

theorem chartCellSamplingRadius_pos (D : InfraredShellData) (k : ℕ) :
    0 < chartCellSamplingRadius D k :=
  (mul_pos (by norm_num) (div_pos D.dStar.property (by positivity))).trans_le (le_max_left _ _)

/-- The concrete circular interpolation at the native slow radius. -/
@[instance_reducible] noncomputable def chartCellSampler : JetSamplingKernel where
  kernel D k := shellInverseFourierInterpolation (jetCircularSamplingCutoff
    (chartCellSamplingRadius D k))
  plateau := chartCellSamplingRadius
  Valid D k := 2 * chartCellSamplingRadius D k < Real.pi
  valid_of_zero D _ k := by linarith [chartCellSamplingRadius_lt D k]
  continuous D k := jetF54Sampling_continuous _ (chartCellSamplingRadius_pos D k)
  row_bound := by
    obtain ⟨C, c, hC, hc, hb⟩ := jetCircularSampling_row_bound
    refine ⟨C, c, hC, hc, fun D k _ κ hκ hcκ z => ?_⟩
    have hs : 0 ≤ infraredScale D k := (div_pos D.dStar.property (by positivity)).le
    have hsd : infraredScale D k ≤ chartCellSamplingRadius D k :=
      (by linarith : infraredScale D k ≤ 2 * infraredScale D k).trans (le_max_left _ _)
    exact hb _ _ hs hsd (chartCellSamplingRadius_pos D k)
      (chartCellSamplingRadius_lt D k).le κ hκ hcκ z
  exact_on_plateau := by
    intro R α φ D k hvalid hR _ z
    simpa only [JetLowFunction.jet_zero] using
      φ.jet_sampling_circularRadius (chartCellSamplingRadius_pos D k) hR hvalid
        JetMultiIndex.zero z

theorem chartCellSampler_valid (D : InfraredShellData) (k : ℕ) :
    chartCellSampler.Valid D k := by
  change 2 * chartCellSamplingRadius D k < Real.pi
  linarith [chartCellSamplingRadius_lt D k]

private theorem chartCellMomentum_norm (q : ℝ × ℝ) :
    momentumNorm q = Real.sqrt 2 * momentumNorm (-chartCellMomentum q) := by
  unfold momentumNorm
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  dsimp [chartCellMomentum]
  ring

/-- Every inner slow momentum lies strictly on the sampling plateau
at the scale whose low-pass is `cutoffLift k`. -/
theorem chartCellSampler_includes_inner (D : InfraredShellData) {k : ℕ} (hk : 1 ≤ k)
    {q : ℝ × ℝ} (hq : cutoffLift k (-chartCellMomentum q) ≠ 0) :
    ‖q‖ < chartCellSampler.plateau D k := by
  let p := -chartCellMomentum q
  have hp : (2 : ℝ) ^ k * momentumNorm p < 2 * Real.pi / 3 := by
    apply lt_of_not_ge
    intro h
    cases k with
    | zero => omega
    | succ k =>
      apply hq
      exact GMT17NativeShell.theta_zero GMT17NativeShell.width_pos
        GMT17NativeShell.width_le_half_pi (by unfold GMT17NativeShell.width; linarith)
  have h' : momentumNorm p < (2 * Real.pi / 3) / (2 : ℝ) ^ k :=
    (lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  calc
    ‖q‖ ≤ momentumNorm q := momentumProductNorm_le q
    _ = Real.sqrt 2 * momentumNorm p := chartCellMomentum_norm q
    _ < Real.sqrt 2 * ((2 * Real.pi / 3) / (2 : ℝ) ^ k) :=
      mul_lt_mul_of_pos_left h' (by positivity)
    _ ≤ chartCellSampler.plateau D k := by
      change _ ≤ max (2 * infraredScale D k) (Real.sqrt 2 * (2 * Real.pi / 3) / 2 ^ max k 1)
      rw [max_eq_left hk, ← mul_div_assoc (Real.sqrt 2) (2 * Real.pi / 3) ((2 : ℝ) ^ k)]
      exact (le_max_right (2 * infraredScale D k) (Real.sqrt 2 * (2 * Real.pi / 3) / (2 : ℝ) ^ k))

end TiltedIsing.Impl.Reference.GMT17Native
