-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardTestedTransfer
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Analyticity of the tested canonical Ward multiplier -/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem analyticOnNhd_integral_wardDenominator
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (f v : X → ℂ)
    (hf : Integrable f μ) (hv : Measurable v) (hBound : ∀ p, ‖v p‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ p, f p / (1 - (z * v p)^2) ∂μ) (ball 0 r) := by
  let a (n : ℕ) := ∫ p, f p * v p ^ (2*n) ∂μ
  let F (n : ℕ) (z : ℂ) := z ^ (2*n) * a n
  let A := ∫ p, ‖f p‖ ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hBoundV (n : ℕ) (p : X) : ‖f p * v p ^ (2*n)‖ ≤ ‖f p‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hBound p))
  have hIntegrable (n : ℕ) : Integrable (fun p => f p * v p ^ (2*n)) μ :=
    hf.norm.mono' (hf.1.mul (hv.pow_const _).aestronglyMeasurable) (.of_forall (hBoundV n))
  have ha (n : ℕ) : ‖a n‖ ≤ A :=
    (norm_integral_le_integral_norm _).trans (integral_mono (hIntegrable n).norm hf.norm (hBoundV n))
  have hr₂ : r^2 < 1 := by nlinarith
  have hGeo : Summable (fun n : ℕ => A * (r^2)^n) :=
    (summable_geometric_of_lt_one (sq_nonneg r) hr₂).mul_left _
  have hF (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : ‖F n z‖ ≤ A * (r^2)^n := by
    rw [show ‖F n z‖ = ‖z‖^(2*n) * ‖a n‖ by simp only [F,norm_mul,norm_pow], pow_mul, mul_comm]
    refine mul_le_mul (ha n) (pow_le_pow_left₀ (sq_nonneg _) ?_ _) (by positivity) hA
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le 2
  have hU := tendstoUniformlyOn_tsum_nat hGeo hF
  have hD : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun z => ∑ j ∈ Finset.range n, F j z) (ball 0 r) :=
    Eventually.of_forall fun n => ((Finset.range n).analyticOnNhd_fun_sum fun j _ =>
      (analyticOnNhd_id.pow (2*j)).mul analyticOnNhd_const).differentiableOn
  refine ((hU.tendstoLocallyUniformlyOn.differentiableOn hD isOpen_ball).analyticOnNhd isOpen_ball).congr
    isOpen_ball fun z hz => ?_
  let B (n : ℕ) (p : X) := f p * ((z * v p)^2)^n
  have hz' : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
  have hzn (p : X) : ‖z * v p‖ ≤ r := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hBound p)).trans hz'
  have hB (n : ℕ) (p : X) : ‖B n p‖ ≤ ‖f p‖ * (r^2)^n := by
    rw [show ‖B n p‖ = ‖f p‖ * (‖z * v p‖^2)^n by
      dsimp only [B]
      rw [norm_mul, norm_pow, norm_pow]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) (hzn p) 2) n) (norm_nonneg _)
  have hBi (n : ℕ) : Integrable (B n) μ := by
    refine (hf.norm.mul_const _).mono'
      (hf.1.mul ((((measurable_const.mul hv).pow_const 2).pow_const n).aestronglyMeasurable))
      (.of_forall (hB n))
  have hBn : Summable fun n => ∫ p, ‖B n p‖ ∂μ := by
    refine hGeo.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    rw [← integral_mul_const]
    exact integral_mono (hBi n).norm (hf.norm.mul_const _) (hB n)
  have hGeom (p : X) : ‖(z * v p)^2‖ < 1 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hzn p) 2).trans_lt hr₂
  have hPt (p : X) : (∑' n, B n p) = f p / (1 - (z * v p)^2) := by
    rw [show (∑' n, B n p) = f p * ∑' n : ℕ, ((z * v p)^2)^n from tsum_mul_left]
    rw [tsum_geometric_of_norm_lt_one (hGeom p), div_eq_mul_inv]
  have hTerm (n : ℕ) : (∫ p, B n p ∂μ) = F n z := by
    have he (p : X) : B n p = z^(2*n) * (f p * v p^(2*n)) := by
      dsimp only [B]
      rw [← pow_mul, mul_pow]
      ring
    simp_rw [he]
    exact integral_const_mul _ _
  calc
    (∑' n, F n z) = ∫ p, ∑' n, B n p ∂μ := by
      simp_rw [← hTerm]
      exact integral_tsum_of_summable_integral_norm hBi hBn
    _ = _ := by simp_rw [hPt]

/-- The canonical equal-label Ward integral is holomorphic in the
dimensionless coupling on every smaller unit disc. The compact
Fourier test is integrable against the bounded phase quotient. -/
theorem packet7C3WardSameMultiplier_tested_analytic
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w)
    (ω : Bool) (φ : (ℝ × ℝ) → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    AnalyticOnNhd ℂ (fun z : ℂ =>
      ∫ p, φ p * packet7C3WardSameMultiplier P (((4 * Real.pi : ℝ) : ℂ) * z) ω p)
      (ball 0 r) := by
  let b := ((4 * Real.pi : ℝ) : ℂ)
  let d := referenceDensityShellDispersion ω
  let v := P.adaptedPotentialFourier
  let β p := star (d p) / (b * d p)
  have hbR : 0 < 4 * Real.pi := by positivity
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr hbR.ne'
  have hd : Continuous d := by
    unfold d
    rw [referenceDensityShellDispersion_eq_linearMap]
    exact (referenceDensityShellDispersionLinearMap ω).continuous
  have hβ : Measurable β :=
    (continuous_star.comp hd).measurable.div (measurable_const.mul hd.measurable)
  have hv : Measurable v := by
    rw [show v = fun p => (referenceLatticeWardGaussianWidthWeight w 0 p : ℂ) from funext hP]
    unfold referenceLatticeWardGaussianWidthWeight
    fun_prop
  have hβB (p : ℝ × ℝ) : ‖β p‖ ≤ (4 * Real.pi)⁻¹ := by
    dsimp only [β]
    rw [norm_div, norm_star, norm_mul, show ‖b‖ = 4 * Real.pi from by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbR], mul_comm (4 * Real.pi), ← div_div]
    by_cases hz : ‖d p‖ = 0
    · simp only [hz, zero_div]
      exact inv_nonneg.mpr hbR.le
    · rw [div_self hz, one_div]
  have hφi : Integrable φ volume := hφ.integrable_of_hasCompactSupport hc
  have hf : Integrable (fun p => φ p * β p) := by
    refine (hφi.norm.mul_const (4 * Real.pi)⁻¹).mono' (hφ.measurable.mul hβ).aestronglyMeasurable
      (.of_forall fun p => ?_)
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hβB p) (norm_nonneg _))
  refine (analyticOnNhd_integral_wardDenominator (fun p => φ p * β p) v hf hv hP.norm_le_one hr hr₁).congr
    isOpen_ball fun z _ => ?_
  apply integral_congr_ae
  filter_upwards [] with p
  have he : v p * (b * z) / b = z * v p := by
    rw [mul_comm b z, ← mul_assoc, mul_div_cancel_right₀ _ hb, mul_comm]
  rw [packet7C3WardSameMultiplier]
  change (φ p * β p) / (1 - (z * v p)^2) = φ p * (β p / (1 - (v p * (b*z) / b)^2))
  rw [he, mul_div_assoc]

end TiltedIsing.Impl.Reference
