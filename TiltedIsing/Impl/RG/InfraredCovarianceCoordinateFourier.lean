-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceSymbolJets
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic

/-! # Coordinate integration by parts for the infrared Fourier estimate

Only fixed-direction derivatives are needed for stretched-exponential
decay. This keeps the reciprocal coordinate bounds connected to the actual
Fourier transform without imposing an analyticity hypothesis.
-/

public section
open MeasureTheory
open scoped ContDiff FourierTransform
namespace TiltedIsing.Impl.RG

/-- Repeated directional derivatives preserve compact support. -/
theorem infraredDirectionalJet_hasCompactSupport (v : ℝ × ℝ) (n : ℕ)
    {f : ℝ × ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (infraredDirectionalJet v n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.fderiv_apply ℝ v

/-- Repeated directional derivatives of a smooth function are smooth. -/
theorem infraredDirectionalJet_contDiff (v : ℝ × ℝ) (n : ℕ)
    {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (infraredDirectionalJet v n f) :=
  contDiff_iff_contDiffAt.mpr (fun _ => infraredDirectionalJet_contDiffAt v n hf.contDiffAt)

/-- One actual directional integration by parts in the source momentum pairing. -/
theorem infrared_fourierIntegral_directional
    {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (v w : ℝ × ℝ) :
    VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ (fun q => fderiv ℝ f q v) w =
      (2 * Real.pi * Complex.I * (momentumPairing v w : ℂ)) *
        VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ f w := by
  have hfi : Integrable f (volume : Measure (ℝ × ℝ)) :=
    hf.continuous.integrable_of_hasCompactSupport hcompact
  have hdi : Integrable (fderiv ℝ f) :=
    ((contDiff_infty_iff_fderiv.mp hf).2.continuous).integrable_of_hasCompactSupport
      (hcompact.fderiv ℝ)
  have h := congrArg (fun F => F w v)
    (VectorFourier.fourierIntegral_fderiv (L := momentumPairingCLM)
      hfi (hf.differentiable (by simp)) hdi)
  rw [Real.fourierIntegral_continuousLinearMap_apply' hdi] at h
  simpa [VectorFourier.fourierSMulRight_apply, momentumPairingCLM_apply, smul_eq_mul, mul_assoc] using h

/-- The Fourier transform of an actual order-n directional derivative. -/
theorem infrared_fourierIntegral_directionalJet
    {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (v w : ℝ × ℝ) (n : ℕ) :
    VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ (infraredDirectionalJet v n f) w =
      (2 * Real.pi * Complex.I * (momentumPairing v w : ℂ)) ^ n *
        VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ f w := by
  induction n with
  | zero => simp [infraredDirectionalJet]
  | succ n ih =>
    rw [infraredDirectionalJet,
      infrared_fourierIntegral_directional (infraredDirectionalJet_contDiff v n hf)
        (infraredDirectionalJet_hasCompactSupport v n hcompact), ih, pow_succ]
    ring

/-- The all-order Fourier moment estimate from actual directional L¹ bounds. -/
theorem infrared_fourierIntegral_coordinate_moment
    {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (v w : ℝ × ℝ) (A B : ℝ)
    (hjet : ∀ n, ∫ q, ‖infraredDirectionalJet v n f q‖ ≤
      A * B ^ n * (Nat.factorial n : ℝ) ^ 2) (n : ℕ) :
    |momentumPairing v w| ^ n *
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ f w‖ ≤
      A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  have hnorm := congrArg norm (infrared_fourierIntegral_directionalJet hf hcompact v w n)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, abs_of_pos Real.pi_pos] at hnorm
  norm_num only [Complex.norm_ofNat] at hnorm
  have hπ : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hpow : 1 ≤ (2 * Real.pi) ^ n := one_le_pow₀ hπ
  calc
    _ ≤ ((2 * Real.pi) * |momentumPairing v w|) ^ n *
        ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ f w‖ := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hpow
        (show 0 ≤ |momentumPairing v w| ^ n *
          ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
            momentumPairingCLM.toLinearMap₁₂ f w‖ by positivity)]
    _ = ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ (infraredDirectionalJet v n f) w‖ := hnorm.symm
    _ ≤ ∫ q, ‖infraredDirectionalJet v n f q‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    _ ≤ _ := hjet n

/-- Coordinate L¹ Gevrey bounds imply uniform stretched-exponential decay
in the product norm; the source Euclidean norm is equivalent by the `momentumNorm_le_sqrt_two_mul_productNorm`. -/
theorem infrared_fourierIntegral_decay_of_coordinate_integrals
    {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hjetX : ∀ n, ∫ q, ‖infraredDirectionalJet (1, 0) n f q‖ ≤
      A * B ^ n * (Nat.factorial n : ℝ) ^ 2)
    (hjetY : ∀ n, ∫ q, ‖infraredDirectionalJet (0, 1) n f q‖ ≤
      A * B ^ n * (Nat.factorial n : ℝ) ^ 2) (w : ℝ × ℝ) :
    ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
      momentumPairingCLM.toLinearMap₁₂ f w‖ ≤
      4 * A * Real.exp (-(Real.log 4 / 4) * Real.sqrt (‖w‖ / B)) := by
  rcases le_total |w.2| |w.1| with hx | hy
  · have hnorm : ‖w‖ = |w.1| := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_eq_left hx]
    have h := gevreyTwo_moment_bound_decay
      (fun t => VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ f (t, w.2)) A B hA hB
      (fun t n => by simpa [momentumPairing] using
        infrared_fourierIntegral_coordinate_moment hf hcompact (1, 0) (t, w.2) A B hjetX n)
      w.1
    simpa [hnorm] using h
  · have hnorm : ‖w‖ = |w.2| := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_eq_right hy]
    have h := gevreyTwo_moment_bound_decay
      (fun t => VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ f (w.1, t)) A B hA hB
      (fun t n => by simpa [momentumPairing] using
        infrared_fourierIntegral_coordinate_moment hf hcompact (0, 1) (w.1, t) A B hjetY n)
      w.2
    simpa [hnorm] using h

end TiltedIsing.Impl.RG
