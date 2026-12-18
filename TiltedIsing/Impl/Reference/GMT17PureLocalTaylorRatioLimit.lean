-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellFiniteSize
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import Mathlib.Tactic

/-! # Single-line thermodynamic limit with varying scalar normalization

The ratio entering a shell is produced by the previous integration.
A common Lipschitz estimate in the ratio disc allows the single-line
limit to be used when this finite-volume ratio also converges.
-/

public section

open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (P : GMT20Parameters) (c0 : ℝ)

private theorem absorbedRatio_sub_le {χ : ℝ} (hχ : χ ∈ Set.Icc 0 1)
    {z z' : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hz' : ‖z'‖ ≤ 1 / 2) :
    ‖(1 + z) / (1 + z * (χ : ℂ)) - (1 + z') / (1 + z' * (χ : ℂ))‖ ≤ 4 * ‖z - z'‖ := by
  have hden (v : ℂ) (hv : ‖v‖ ≤ 1 / 2) : 1 / 2 ≤ ‖1 + v * (χ : ℂ)‖ := by
    have h : ‖v * (χ : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) hχ.2).trans hv
    have hb := norm_sub_norm_le (1 : ℂ) (-(v * (χ : ℂ)))
    rw [norm_one, norm_neg, sub_neg_eq_add] at hb
    linarith
  have hz0 : 1 + z * (χ : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [hden z hz])
  have hz0' : 1 + z' * (χ : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [hden z' hz'])
  have h :
      (1 + z) / (1 + z * (χ : ℂ)) - (1 + z') / (1 + z' * (χ : ℂ)) =
        (z - z') * (1 - (χ : ℂ)) / ((1 + z * (χ : ℂ)) * (1 + z' * (χ : ℂ))) := by
    rw [div_sub_div _ _ hz0 hz0']
    congr 1
    ring
  rw [h, norm_div, norm_mul (z - z'), norm_mul (1 + z * (χ : ℂ)),
    ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hχ.2)]
  refine (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hχ.2))
    (by norm_num : 0 < (1 / 2 : ℝ) * (1 / 2))
    (mul_le_mul (hden z hz) (hden z' hz') (by norm_num) (by positivity))).trans ?_
  norm_num
  nlinarith [mul_nonneg (norm_nonneg (z - z')) hχ.1]

private theorem shellMultiplier_zero_sub_ratio_le (w : ℤˣ) (q : ℝ × ℝ)
    {z z' : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hz' : ‖z'‖ ≤ 1 / 2) :
    ‖P.shellMultiplier c0 0 z w q - P.shellMultiplier c0 0 z' w q‖ ≤
      4 * ‖z - z'‖ * ‖P.shellMultiplier c0 0 0 w q‖ := by
  let χ := (P.irCutoff c0 0 q : ℂ)
  have hm (v : ℂ) : P.shellMultiplier c0 0 v w q =
      P.shellMultiplier c0 0 0 w q * ((1 + v) / (1 + v * χ)) := by
    simp only [shellMultiplier, absorbedShell, zero_mul, add_zero, mul_one, div_one]
    dsimp only [χ]
    ring
  rw [hm z, hm z', ← mul_sub, norm_mul, mul_comm ‖P.shellMultiplier c0 0 0 w q‖]
  exact mul_le_mul_of_nonneg_right (absorbedRatio_sub_le (P.irCutoff_mem c0 0 q) hz hz') (norm_nonneg _)

/-- A scale-one torus jet line is uniformly Lipschitz in its absorbed
ratio, including along varying displacements and growing tori. -/
theorem norm_torusTaylorShell_sub_ratio_le (hc : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z z' : ℂ}, ‖z‖ ≤ 1 / 2 → ‖z'‖ ≤ 1 / 2 →
      ∀ w a b {L : ℝ}, 0 < L → ∀ x,
        ‖torusProbeKernel c0 L (P.taylorShellSymbol c0 z w a b) x -
          torusProbeKernel c0 L (P.taylorShellSymbol c0 z' w a b) x‖ ≤ C * ‖z - z'‖ := by
  let D := (max 1 c0)^8
  let B := 192 * c0 / (Real.pi^2 * P.sqrtDisc)
  have hB : 0 < B := by dsimp [B]; positivity [P.sqrtDisc_pos]
  refine ⟨D * 4 * B, by dsimp [D]; positivity, ?_⟩
  intro z z' hz hz' w a b L hL x
  let F (n : ℤ × ℤ) := Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ))
  have hF (n : ℤ × ℤ) : ‖F n‖ = 1 := by simp [F, Complex.norm_exp_I_mul_ofReal]
  have hj (o : TaylorJetOrder) (q : ℝ × ℝ) (hq : planeNorm q ≤ c0) :
      ‖taylorJetMultiplier o q‖ ≤ (max 1 c0) ^ 4 := by
    refine (norm_taylorJetMultiplier_le_of_planeNorm_le (hq.trans (le_max_right (1 : ℝ) c0)) o).trans ?_
    exact pow_le_pow_right₀ (le_max_left (1 : ℝ) c0) (by have := o.1.isLt; have := o.2.isLt; omega)
  change ‖(((L ^ 2)⁻¹ : ℝ) : ℂ) * (∑ n ∈ irModes c0 L, P.taylorShellSymbol c0 z w a b (adaptedMode L n) * F n) -
    (((L ^ 2)⁻¹ : ℝ) : ℂ) * (∑ n ∈ irModes c0 L, P.taylorShellSymbol c0 z' w a b (adaptedMode L n) * F n)‖ ≤ _
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (L ^ 2)⁻¹ * ∑ n ∈ irModes c0 L,
      (D * 4 * ‖z - z'‖) * ‖P.shellMultiplier c0 0 0 w (adaptedMode L n)‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      let q := adaptedMode L n
      have hq : planeNorm q ≤ c0 := by
        have hm := (Finset.mem_filter.mp hn).2
        exact hm.le
      rw [← sub_mul, norm_mul, hF, mul_one]
      simp only [taylorShellSymbol, ← mul_sub, norm_mul]
      calc
        _ ≤ ((max 1 c0)^4 * (max 1 c0)^4) *
            (4 * ‖z - z'‖ * ‖P.shellMultiplier c0 0 0 w q‖) :=
          mul_le_mul (mul_le_mul (hj a q hq) (hj b q hq) (norm_nonneg _) (by positivity))
            (P.shellMultiplier_zero_sub_ratio_le c0 w q hz hz') (norm_nonneg _) (by positivity)
        _ = _ := by dsimp [D, q]; ring
    _ = (D * 4 * ‖z - z'‖) *
        ((L ^ 2)⁻¹ * ∑ n ∈ irModes c0 L, ‖P.shellMultiplier c0 0 0 w (adaptedMode L n)‖) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (D * 4 * ‖z - z'‖) * B := by
      have h := P.sum_norm_shellMultiplier_le_scale c0 hc hL 0 (z := 0) (by simp) w
      exact mul_le_mul_of_nonneg_left (by simpa [B] using h) (by positivity)
    _ = _ := by ring

/-- A single finite-volume jet line tends to the planar jet line when
its displacement and scalar ratio converge. -/
theorem tendsto_torusTaylorShell_of_ratio_tendsto (hc : 0 < c0)
    {z : ℝ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀))
    (hzdisc : ∀ᶠ L in atTop, ‖z L‖ ≤ 1 / 2) (hz₀ : ‖z₀‖ ≤ 1 / 2)
    (w : ℤˣ) (a b : TaylorJetOrder)
    {x : ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun L => torusProbeKernel c0 L (P.taylorShellSymbol c0 (z L) w a b) (x L)) atTop
      (𝓝 (shellInverseFourierInterpolation (P.taylorShellSymbol c0 z₀ w a b) x₀)) := by
  obtain ⟨C, hC, h⟩ := P.norm_torusTaylorShell_sub_ratio_le c0 hc
  let F (L : ℝ) := torusProbeKernel c0 L (P.taylorShellSymbol c0 (z L) w a b) (x L)
  let G (L : ℝ) := torusProbeKernel c0 L (P.taylorShellSymbol c0 z₀ w a b) (x L)
  have hG := P.tendsto_taylorShellSymbol_atTop c0 hc hz₀ w a b hx
  change Tendsto G atTop _ at hG
  have hZ : Tendsto (fun L => ‖F L - G L‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [hzdisc, eventually_gt_atTop (0 : ℝ)] with L hL hLp
      exact h hL hz₀ w a b hLp (x L)
    · simpa using (tendsto_const_nhds (x := C)).mul (hz.sub_const z₀).norm
  have hg := (tendsto_zero_iff_norm_tendsto_zero.mpr hZ).add hG
  simpa only [sub_add_cancel, zero_add] using hg

end TiltedIsing.Impl.Reference.GMT20Parameters
