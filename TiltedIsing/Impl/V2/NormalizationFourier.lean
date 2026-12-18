-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.Transfer.HmsosSchwartzCellCovariance
import TiltedIsing.Impl.Height.LogKernelGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

open MeasureTheory Filter Topology
open scoped ComplexConjugate RealInnerProductSpace SchwartzMap
open TiltedIsing.Impl.Height
open TiltedIsing.Impl.Transfer

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem normalization_fourier_firstMoment (f : 𝓢(Plane, ℝ))
    (hf : (∫ x, f x) = 0) (p : Plane) :
    ‖logKernelFourierTransform f p‖ ≤ ‖p‖ * ∫ x, ‖x‖ * ‖f x‖ := by
  have hphase (x : Plane) : ‖logKernelPhase p x - 1‖ ≤ ‖p‖ * ‖x‖ := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -inner ℝ p x)
    rw [logKernelPhase]
    push_cast at h
    rw [mul_comm Complex.I] at h
    exact h.trans (by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm p x)
  have hi : Integrable (fun x => logKernelPhase p x * (f x : ℂ)) :=
    f.integrable.ofReal.bdd_mul (c := 1)
      (logKernelPhase_continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => le_of_eq (logKernelPhase_norm p x))
  have heq : logKernelFourierTransform f p =
      ∫ x, (logKernelPhase p x - 1) * (f x : ℂ) := by
    simp_rw [sub_mul, one_mul]
    have he := integral_sub hi f.integrable.ofReal
    change (∫ x : Plane, logKernelPhase p x * (f x : ℂ) - (f x : ℂ)) =
      (∫ x : Plane, logKernelPhase p x * (f x : ℂ)) - (∫ x : Plane, (f x : ℂ)) at he
    rw [he, integral_complex_ofReal, hf, Complex.ofReal_zero, sub_zero]
    rfl
  have hm : Integrable (fun x => ‖x‖ * ‖f x‖) := by simpa using f.integrable_pow_mul volume 1
  rw [heq, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hm.const_mul _)
  filter_upwards with x
  rw [norm_mul, Complex.norm_real, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hphase x) (norm_nonneg _)

/-- The singular frequency weight against a fixed centered Schwartz transform is integrable. -/
private theorem normalization_fourier_weight (g : 𝓢(Plane, ℝ)) (hg : (∫ x, g x) = 0) :
    Integrable (fun p => ‖logKernelFourierTransform g p‖ / ‖p‖) := by
  let G := schwartzSourceFourier g
  have hG (p : Plane) : G p = logKernelFourierTransform g p := schwartzSourceFourier_apply g p
  have hG₀ : G 0 = 0 := by rw [hG, logKernelFourierTransform_zero, hg, Complex.ofReal_zero]
  let d := SchwartzMap.seminorm ℂ 0 1 G
  let S := Metric.closedBall (0 : Plane) 1
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hlocal : Integrable (S.indicator fun _ => d) :=
    (integrableOn_const (C := d) (isCompact_closedBall (0 : Plane) 1).measure_lt_top.ne).integrable_indicator hS
  apply (hlocal.add G.integrable.norm).mono'
  · simp_rw [← hG]
    exact (G.continuous.norm.measurable.div continuous_norm.measurable).aestronglyMeasurable
  · filter_upwards with p
    simp only [← hG, Pi.add_apply, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      apply le_add_of_le_of_nonneg _ (norm_nonneg _)
      exact div_le_of_le_mul₀ (norm_nonneg _) (apply_nonneg _ _)
        (logKernelSchwartz_vanishes_linearly G hG₀ p)
    · rw [Set.indicator_of_notMem hp, zero_add]
      have hp' : 1 ≤ ‖p‖ := by
        exact le_of_lt (by simpa [S, Metric.mem_closedBall, dist_zero_right, not_le] using hp)
      exact div_le_self (norm_nonneg _) hp'

private theorem normalization_fourier_estimate (A : Plane ≃ₗ[ℝ] Plane)
    (f g : 𝓢(Plane, ℝ)) (hf : (∫ x, f x) = 0) (hg : (∫ x, g x) = 0) :
    ‖∫ p, logKernelFourierTransform f p * conj (logKernelFourierTransform g p) /
      (‖A p‖ ^ 2 : ℝ)‖ ≤
      (∫ x, ‖x‖ * ‖f x‖) *
        (‖(A.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖ ^ 2 *
          ∫ p, ‖logKernelFourierTransform g p‖ / ‖p‖) := by
  let M : ℝ := ∫ x, ‖x‖ * ‖f x‖
  let N := ‖(A.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => by positivity)
  rw [← integral_const_mul, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    (((normalization_fourier_weight g hg).const_mul (N ^ 2)).const_mul M) ?_
  filter_upwards with p
  by_cases hp : p = 0
  · simp [hp]
  have hp₀ : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hAp : 0 < ‖A p‖ := norm_pos_iff.mpr (fun h => hp (A.injective (h.trans A.map_zero.symm)))
  have hs : ‖p‖ ^ 2 ≤ N ^ 2 * ‖A p‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_le_inverseDispersion_norm A p)
  have hratio : ‖p‖ / ‖A p‖ ^ 2 ≤ N ^ 2 / ‖p‖ := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hAp) hp₀).mpr
    simpa [pow_two, mul_comm (N ^ 2)] using hs
  simp only [norm_div, norm_mul, Complex.norm_real, Complex.norm_conj,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖A p‖)]
  change _ ≤ M * (N ^ 2 * (‖logKernelFourierTransform g p‖ / ‖p‖))
  calc
    _ ≤ (‖p‖ * M) * ‖logKernelFourierTransform g p‖ / ‖A p‖ ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (normalization_fourier_firstMoment f hf p) (norm_nonneg _))
        (by positivity)
    _ = M * ‖logKernelFourierTransform g p‖ * (‖p‖ / ‖A p‖ ^ 2) := by ring
    _ ≤ M * ‖logKernelFourierTransform g p‖ * (N ^ 2 / ‖p‖) :=
      mul_le_mul_of_nonneg_left hratio (mul_nonneg hM (norm_nonneg _))
    _ = M * (N ^ 2 * (‖logKernelFourierTransform g p‖ / ‖p‖)) := by ring

private theorem normalization_fourier_tendsto_left (a : ℝ) (A : Plane ≃ₗ[ℝ] Plane)
    (F : ℕ → 𝓢(Plane, ℝ)) (f g : 𝓢(Plane, ℝ))
    (hF : ∀ n, (∫ x, F n x) = 0) (hf : (∫ x, f x) = 0) (hg : (∫ x, g x) = 0)
    (hm : Tendsto (fun n => ∫ x, ‖x‖ * ‖F n x - f x‖) atTop (𝓝 0)) :
    Tendsto (fun n => diagonalHeightFourierCovariance a A (F n) g) atTop
      (𝓝 (diagonalHeightFourierCovariance a A f g)) := by
  let I (v : 𝓢(Plane, ℝ)) (p : Plane) := logKernelFourierTransform v p *
    conj (logKernelFourierTransform g p) / (‖A p‖ ^ 2 : ℝ)
  have hdiff (n : ℕ) : (∫ p, I (F n) p) - (∫ p, I f p) = ∫ p, I (F n - f) p := by
    rw [← integral_sub (schwartz_fourierProduct_integrable A (F n) g (hF n) hg)
      (schwartz_fourierProduct_integrable A f g hf hg)]
    apply integral_congr_ae
    filter_upwards with p
    have he : logKernelFourierTransform (⇑(F n - f)) p =
        logKernelFourierTransform (F n) p - logKernelFourierTransform f p :=
      logKernelFourierTransform_sub_of_integrable (F n).integrable f.integrable p
    simp only [I, he, sub_mul, sub_div]
  have hv : Tendsto (fun n => ∫ p, I (F n) p) atTop (𝓝 (∫ p, I f p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [hdiff]
    let K := ‖(A.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖ ^ 2 *
      ∫ p, ‖logKernelFourierTransform g p‖ / ‖p‖
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hm.mul_const K)
    have hn : (∫ x, (F n - f) x) = 0 := by
      change (∫ x, F n x - f x) = 0
      rw [integral_sub (F n).integrable f.integrable, hF n, hf, sub_zero]
    exact normalization_fourier_estimate A (F n - f) g hn hg
  exact (hv.const_mul (a : ℂ)).div_const _

private theorem normalization_fourier_conj (a : ℝ) (A : Plane ≃ₗ[ℝ] Plane)
    (f g : Plane → ℝ) :
    conj (diagonalHeightFourierCovariance a A f g) = diagonalHeightFourierCovariance a A g f := by
  unfold diagonalHeightFourierCovariance
  rw [map_div₀, map_mul, ← integral_conj]
  push_cast
  simp only [map_pow, Complex.conj_ofReal, map_ofNat, map_mul, map_div₀, Complex.conj_conj, mul_comm]

private theorem normalization_fourier_tendsto_right (a : ℝ) (A : Plane ≃ₗ[ℝ] Plane)
    (G : ℕ → 𝓢(Plane, ℝ)) (f g : 𝓢(Plane, ℝ))
    (hG : ∀ n, (∫ x, G n x) = 0) (hf : (∫ x, f x) = 0) (hg : (∫ x, g x) = 0)
    (hm : Tendsto (fun n => ∫ x, ‖x‖ * ‖G n x - g x‖) atTop (𝓝 0)) :
    Tendsto (fun n => diagonalHeightFourierCovariance a A f (G n)) atTop
      (𝓝 (diagonalHeightFourierCovariance a A f g)) := by
  simpa only [Function.comp_def, normalization_fourier_conj] using
    (Complex.continuous_conj.tendsto _).comp
      (normalization_fourier_tendsto_left a A G g f hG hg hf hm)

end TiltedIsing.V2
