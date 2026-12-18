-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceCoordinateFourier
import Mathlib.Tactic

/-! # Spatial differentiation and multiplication of the Fourier symbol

These are identities for actual derivatives of the continuous Fourier
interpolation, not definitions of replacement derivative kernels
(Lemma 5.18 [`lem:infrared-covariance`]; the proof of Lemma 5.18 [`lem:infrared-covariance`]).
-/

public section
open MeasureTheory
open scoped FourierTransform ContDiff
namespace TiltedIsing.Impl.RG

/-- The first momentum moment is integrable for a continuous compactly
supported multiplier. -/
theorem infrared_compact_first_moment {f : ℝ × ℝ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun q => ‖q‖ * ‖f q‖) := by
  exact (continuous_norm.mul hf.norm).integrable_of_hasCompactSupport hc.norm.mul_left

/-- Actual spatial differentiation of Mathlib's Fourier transform inserts
the corresponding linear momentum factor. -/
theorem infrared_fourierIntegral_spatial_directional {f : ℝ × ℝ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) (v w : ℝ × ℝ) :
    fderiv ℝ (VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
      momentumPairingCLM.toLinearMap₁₂ f) w v =
      VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (fun q => -(2 * Real.pi * Complex.I) * (momentumPairing q v : ℂ) * f q) w := by
  have hfi : Integrable f (volume : Measure (ℝ × ℝ)) := hf.integrable_of_hasCompactSupport hc
  have hmoment := infrared_compact_first_moment hf hc
  have hsmul : Integrable (VectorFourier.fourierSMulRight momentumPairingCLM f) := by
    apply (hmoment.const_mul (2 * Real.pi * ‖momentumPairingCLM‖)).mono'
      hfi.aestronglyMeasurable.fourierSMulRight
    filter_upwards with q
    exact (VectorFourier.norm_fourierSMulRight_le _ _ _).trans_eq (by ring)
  rw [(VectorFourier.hasFDerivAt_fourierIntegral momentumPairingCLM hfi hmoment w).fderiv,
    Real.fourierIntegral_continuousLinearMap_apply' hsmul]
  congr 1
  funext q
  simp only [VectorFourier.fourierSMulRight_apply, momentumPairingCLM_apply,
    RCLike.real_smul_eq_coe_mul, smul_eq_mul]
  simp only [mul_assoc, mul_comm, mul_left_comm]
  rfl

/-- All actual directional derivatives of a Fourier transform can be
computed by iterating multiplication by the momentum factor. -/
theorem infrared_fourierIntegral_spatial_directionalJet {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℝ × ℝ) (n : ℕ) :
    infraredDirectionalJet v n
      (VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ f) =
      VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (fun q => (-(2 * Real.pi * Complex.I) * (momentumPairing q v : ℂ)) ^ n * f q) := by
  induction n with
  | zero => simp [infraredDirectionalJet]
  | succ n ih =>
    let F := fun q => (-(2 * Real.pi * Complex.I) * (momentumPairing q v : ℂ)) ^ n * f q
    have hp : ContDiff ℝ ∞ (fun q => (momentumPairing q v : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (momentumPairingCLM.flip v).contDiff
    have hF : ContDiff ℝ ∞ F := ((contDiff_const.mul hp).pow n).mul hf
    have hFc : HasCompactSupport F := hc.mul_left
    simp only [infraredDirectionalJet, ih]
    funext w
    rw [infrared_fourierIntegral_spatial_directional hF.continuous hFc]
    congr 1
    funext q
    dsimp [F]
    ring

/-- The exact two-coordinate spatial derivative identity, with arbitrary
multi-index and the actual continuous Fourier transform. -/
theorem infrared_fourierIntegral_spatial_multiPartial {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (a b : ℕ) :
    shellMultiPartial
      (VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ f) (a, b) =
      VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ (fun q =>
          (-(2 * Real.pi * Complex.I) * (q.1 : ℂ)) ^ a *
          (-(2 * Real.pi * Complex.I) * (q.2 : ℂ)) ^ b * f q) := by
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  rw [infrared_fourierIntegral_spatial_directionalJet hf hc (0, 1) b]
  let F := fun q : ℝ × ℝ =>
    (-(2 * Real.pi * Complex.I) * (momentumPairing q (0, 1) : ℂ)) ^ b * f q
  have hp : ContDiff ℝ ∞ (fun q => (momentumPairing q (0, 1) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (momentumPairingCLM.flip (0, 1)).contDiff
  have hF : ContDiff ℝ ∞ F := ((contDiff_const.mul hp).pow b).mul hf
  have hFc : HasCompactSupport F := hc.mul_left
  rw [infrared_fourierIntegral_spatial_directionalJet hF hFc (1, 0) a]
  congr 1
  funext q
  simp [F, momentumPairing, mul_assoc]

end TiltedIsing.Impl.RG
