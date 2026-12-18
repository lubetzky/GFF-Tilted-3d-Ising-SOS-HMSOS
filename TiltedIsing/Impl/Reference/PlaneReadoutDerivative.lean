-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimSecond
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # First derivatives of the two-field plane readout

The quadratic local term is the first derivative of the corresponding two-field Fourier
readout.  The proof uses the second displacement moment to control the exponential remainder.
-/

@[expose] public section

open MeasureTheory Filter
open Asymptotics
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem exp_remainder_norm_le (z : ℂ) (hz : z.re = 0) :
    ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 := by
  rw [← sq_mul_integral_exp_segment z]
  rw [norm_mul]
  have hseg := norm_segmentIntegral_le_one 1 hz
  calc
    ‖z ^ 2‖ * ‖segmentIntegral 1 z‖ ≤ ‖z‖ ^ 2 * 1 := by
        rw [norm_pow]
        exact mul_le_mul_of_nonneg_left hseg (sq_nonneg _)
    _ = ‖z‖ ^ 2 := mul_one _

/-- A vector-measure Fourier integral is differentiable along a real scaling path when its
exponent is imaginary and has an integrable second moment. -/
theorem hasDerivAt_vectorIntegral_expLinear
    {X : Type*} [MeasurableSpace X]
    (U : VectorMeasure X ℂ) [IsFiniteMeasure U.variation]
    (Φ : X → ℂ) (hΦ : Measurable Φ)
    (hΦre : ∀ x, (Φ x).re = 0)
    (hΦsq : Integrable (fun x => ‖Φ x‖ ^ 2) U.variation)
    (a : ℝ) :
    HasDerivAt
      (fun t : ℝ => ∫ᵛ x, Complex.exp ((t : ℂ) * Φ x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; U])
      (∫ᵛ x, Φ x * Complex.exp ((a : ℂ) * Φ x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; U]) a := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let F (t : ℝ) (x : X) := Complex.exp ((t : ℂ) * Φ x)
  let dF (x : X) := Φ x * Complex.exp ((a : ℂ) * Φ x)
  let R (t : ℝ) (x : X) := F t x - F a x - ((t - a : ℝ) : ℂ) * dF x
  have hΦnorm : Integrable (fun x => ‖Φ x‖) U.variation := by
    refine (hΦsq.add (integrable_const (1 : ℝ))).mono' hΦ.aestronglyMeasurable.norm ?_
    filter_upwards with x
    change ‖‖Φ x‖‖ ≤ ‖Φ x‖ ^ 2 + 1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      (show ‖Φ x‖ ≤ ‖Φ x‖ ^ 2 + 1 by
        nlinarith [sq_nonneg (‖Φ x‖ - (1 / 2 : ℝ))])
  have hΦint : U.Integrable Φ :=
    ⟨hΦ.aestronglyMeasurable,
      (hasFiniteIntegral_norm_iff Φ).mp hΦnorm.hasFiniteIntegral⟩
  have hExpMeas (t : ℝ) : Measurable (F t) := by
    dsimp [F]
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul hΦ)
  have hExpNorm (t : ℝ) (x : X) : ‖F t x‖ = 1 := by
    dsimp [F]
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, hΦre x, mul_zero]
    simp
  have hExpInt (t : ℝ) : U.Integrable (F t) := by
    refine ⟨(hExpMeas t).aestronglyMeasurable, ?_⟩
    have hfi : HasFiniteIntegral (fun _ : X => (1 : ℝ)) U.variation :=
      (integrable_const (1 : ℝ) : Integrable (fun _ : X => (1 : ℝ)) U.variation).hasFiniteIntegral
    exact hfi.congr' (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_one] using (hExpNorm t x).symm)
  have hdFmeas : Measurable dF := by
    dsimp [dF]
    exact hΦ.mul (hExpMeas a)
  have hdFnorm : Integrable (fun x => ‖dF x‖) U.variation := by
    have h := hΦnorm.mul_const (1 : ℝ)
    refine h.congr ?_
    filter_upwards with x
    simp only [dF, norm_mul]
    rw [show ‖Complex.exp ((a : ℂ) * Φ x)‖ = 1 by
      simpa only [F] using hExpNorm a x]
  have hdFint : U.Integrable dF :=
    ⟨hdFmeas.aestronglyMeasurable,
      (hasFiniteIntegral_norm_iff dF).mp hdFnorm.hasFiniteIntegral⟩
  have hRmeas (t : ℝ) : Measurable (R t) := by
    dsimp [R, F, dF]
    fun_prop
  have hRbound (t : ℝ) (x : X) :
      ‖R t x‖ ≤ ‖t - a‖ ^ 2 * ‖Φ x‖ ^ 2 := by
    let h : ℝ := t - a
    have hzre : (((h : ℂ) * Φ x).re) = 0 := by
      simp [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hΦre x]
    have hremainder := exp_remainder_norm_le ((h : ℂ) * Φ x) hzre
    have hfactor : R t x = Complex.exp ((a : ℂ) * Φ x) *
        (Complex.exp ((h : ℂ) * Φ x) - 1 - (h : ℂ) * Φ x) := by
      dsimp [R, F, dF, h]
      have he : (t : ℂ) * Φ x = (a : ℂ) * Φ x + ((t - a : ℝ) : ℂ) * Φ x := by
        push_cast
        ring
      rw [he, Complex.exp_add]
      ring
    rw [hfactor, norm_mul,
      show ‖Complex.exp ((a : ℂ) * Φ x)‖ = 1 by
        simpa only [F] using hExpNorm a x]
    have hznorm : ‖(h : ℂ) * Φ x‖ = ‖h‖ * ‖Φ x‖ := by
      rw [norm_mul, Complex.norm_real]
    rw [hznorm] at hremainder
    calc
      1 * ‖Complex.exp ((h : ℂ) * Φ x) - 1 - (h : ℂ) * Φ x‖ ≤
          (‖h‖ * ‖Φ x‖) ^ 2 := by simpa using hremainder
      _ = ‖t - a‖ ^ 2 * ‖Φ x‖ ^ 2 := by
        simp only [h, mul_pow]
  have hRnorm (t : ℝ) : Integrable (fun x => ‖R t x‖) U.variation := by
    have hbound : Integrable (fun x => ‖t - a‖ ^ 2 * ‖Φ x‖ ^ 2) U.variation :=
      hΦsq.const_mul _
    refine hbound.mono' (hRmeas t).aestronglyMeasurable.norm ?_
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hRbound t x
  have hRint (t : ℝ) : U.Integrable (R t) := by
    refine ⟨(hRmeas t).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_norm_iff (R t)).mp (hRnorm t).hasFiniteIntegral
  have hderivint (t : ℝ) :
      U.Integrable (fun x => Φ x * Complex.exp ((t : ℂ) * Φ x)) := by
    have hm : Measurable (fun x => Φ x * Complex.exp ((t : ℂ) * Φ x)) :=
      hΦ.mul (hExpMeas t)
    have hi : Integrable (fun x => ‖Φ x * Complex.exp ((t : ℂ) * Φ x)‖) U.variation := by
      have heq : (fun x => ‖Φ x * Complex.exp ((t : ℂ) * Φ x)‖) = fun x => ‖Φ x‖ := by
        funext x
        rw [norm_mul, Complex.norm_exp]
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hΦre x]
      rw [heq]
      exact hΦnorm
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_norm_iff
      (fun x => Φ x * Complex.exp ((t : ℂ) * Φ x))).mp hi.hasFiniteIntegral
  have hlinear (t : ℝ) :
      (fun x => R t x) = fun x => (F t x - F a x) - ((t - a : ℝ) : ℂ) * dF x := by
    funext x
    rfl
  have hIntegralError (t : ℝ) :
      (∫ᵛ x, R t x ∂[B; U]) =
        (∫ᵛ x, F t x ∂[B; U]) - (∫ᵛ x, F a x ∂[B; U]) -
          ((t - a : ℝ) : ℂ) * (∫ᵛ x, dF x ∂[B; U]) := by
    have hDiff : U.Integrable (fun x => F t x - F a x) := (hExpInt t).sub (hExpInt a)
    have hScale : U.Integrable (fun x => ((t - a : ℝ) : ℂ) * dF x) :=
      (hderivint a).const_mul ((t - a : ℝ) : ℂ)
    calc
      (∫ᵛ x, R t x ∂[B; U]) =
          ∫ᵛ x, (F t x - F a x) - ((t - a : ℝ) : ℂ) * dF x ∂[B; U] := by
        rfl
      _ = (∫ᵛ x, F t x - F a x ∂[B; U]) -
          ∫ᵛ x, ((t - a : ℝ) : ℂ) * dF x ∂[B; U] :=
        VectorMeasure.integral_fun_sub hDiff hScale
      _ = (∫ᵛ x, F t x ∂[B; U]) - (∫ᵛ x, F a x ∂[B; U]) -
          ((t - a : ℝ) : ℂ) * (∫ᵛ x, dF x ∂[B; U]) := by
        rw [VectorMeasure.integral_fun_sub (hExpInt t) (hExpInt a),
          referenceUV_pair_const_mul U dF (hderivint a) ((t - a : ℝ) : ℂ)]
  have hErrorBound (t : ℝ) :
      ‖(∫ᵛ x, F t x ∂[B; U]) - (∫ᵛ x, F a x ∂[B; U]) -
          ((t - a : ℝ) : ℂ) * (∫ᵛ x, dF x ∂[B; U])‖ ≤
        (‖B‖ * (∫ x, ‖Φ x‖ ^ 2 ∂U.variation)) * ‖t - a‖ ^ 2 := by
    rw [← hIntegralError t]
    calc
      _ ≤ ‖B‖ * ∫ x, ‖R t x‖ ∂U.variation := VectorMeasure.norm_integral_le_integral_norm
      _ ≤ ‖B‖ * (∫ x, ‖t - a‖ ^ 2 * ‖Φ x‖ ^ 2 ∂U.variation) := by
        have hmajor : Integrable (fun x => ‖t - a‖ ^ 2 * ‖Φ x‖ ^ 2) U.variation :=
          hΦsq.const_mul _
        have hmono := MeasureTheory.integral_mono_ae (hRnorm t) hmajor
          (Filter.Eventually.of_forall (hRbound t))
        exact mul_le_mul_of_nonneg_left hmono (norm_nonneg B)
      _ = (‖B‖ * (∫ x, ‖Φ x‖ ^ 2 ∂U.variation)) * ‖t - a‖ ^ 2 := by
        rw [MeasureTheory.integral_const_mul]
        ring
  have hM : 0 ≤ ‖B‖ * (∫ x, ‖Φ x‖ ^ 2 ∂U.variation) := by positivity
  rw [hasDerivAt_iff_isLittleO]
  apply isLittleO_iff.2
  intro c hc
  let δ : ℝ := c / (‖B‖ * (∫ x, ‖Φ x‖ ^ 2 ∂U.variation) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hDen : 0 < ‖B‖ * (∫ x, ‖Φ x‖ ^ 2 ∂U.variation) + 1 := by linarith
  have hcoef : (‖B‖ * (∫ x, ‖Φ x‖ ^ 2 ∂U.variation)) * δ ≤ c := by
    dsimp [δ]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hDen).2 (by nlinarith)
  filter_upwards [Metric.ball_mem_nhds a hδ] with t ht
  have hdist : ‖t - a‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using ht
  have hbound := hErrorBound t
  have hnonneg : 0 ≤ ‖t - a‖ := norm_nonneg _
  calc
    _ ≤ (‖B‖ * (∫ x, ‖Φ x‖ ^ 2 ∂U.variation)) * ‖t - a‖ ^ 2 := hbound
    _ ≤ c * ‖t - a‖ := by
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hdist) hM
      calc
        _ = (‖B‖ * (∫ x, ‖Φ x‖ ^ 2 ∂U.variation)) * ‖t - a‖ * ‖t - a‖ := by ring
        _ ≤ c * ‖t - a‖ := by nlinarith [hmul, hcoef]

end TiltedIsing.Impl.Reference.Packet7R1
