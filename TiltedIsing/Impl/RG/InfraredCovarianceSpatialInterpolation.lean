-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceMomentumPowers
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic

/-! # Actual spatial derivatives of the source inverse transform

The normalization here is exactly `dq/(2π)²` with phase `exp(i q·x)`
(Lemma 5.18 [`lem:infrared-covariance`]).
-/

public section
open MeasureTheory
open scoped ContDiff FourierTransform
namespace TiltedIsing.Impl.RG

/-- The first spatial derivative inserts `i q·v` in the source transform. -/
theorem shellInverseFourierInterpolation_directional {f : ℝ × ℝ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) (v x : ℝ × ℝ) :
    fderiv ℝ (shellInverseFourierInterpolation f) x v =
      shellInverseFourierInterpolation
        (fun q => Complex.I * (momentumPairing q v : ℂ) * f q) x := by
  let t : ℝ := -1 / (2 * Real.pi)
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let F := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
    momentumPairingCLM.toLinearMap₁₂ f
  have hFT : DifferentiableAt ℝ F (t • x) :=
    (VectorFourier.hasFDerivAt_fourierIntegral momentumPairingCLM
      (hf.integrable_of_hasCompactSupport hc) (infrared_compact_first_moment hf hc) _).differentiableAt
  have heq : shellInverseFourierInterpolation f = fun y => N • F (t • y) := by
    funext y
    rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral]
    congr 2 <;> ext <;> simp [t, div_eq_mul_inv, mul_comm]
  have hcomp : DifferentiableAt ℝ (fun y => F (t • y)) x :=
    hFT.comp x (differentiableAt_id.const_smul t)
  rw [heq, fderiv_fun_const_smul hcomp N, fderiv_comp_smul]
  simp only [smul_apply]
  change N • (t • fderiv ℝ F (t • x) v) = _
  rw [infrared_fourierIntegral_spatial_directional hf hc]
  rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral]
  have ht : (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)) = t • x := by
    ext <;> simp [t, div_eq_mul_inv, mul_comm]
  rw [ht]
  congr 1
  simp only [VectorFourier.fourierIntegral]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with q
  rw [smul_comm]
  congr 1
  simp only [RCLike.real_smul_eq_coe_mul]
  dsimp [t]
  push_cast
  field_simp

/-- Repeated actual directional derivatives insert powers of momentum. -/
theorem shellInverseFourierInterpolation_directionalJet {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℝ × ℝ) (n : ℕ) :
    infraredDirectionalJet v n (shellInverseFourierInterpolation f) =
      shellInverseFourierInterpolation
        (fun q => (Complex.I * (momentumPairing q v : ℂ)) ^ n * f q) := by
  induction n with
  | zero => simp [infraredDirectionalJet]
  | succ n ih =>
    let F := fun q => (Complex.I * (momentumPairing q v : ℂ)) ^ n * f q
    have hp : ContDiff ℝ ∞ (fun q => (momentumPairing q v : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (momentumPairingCLM.flip v).contDiff
    have hF : ContDiff ℝ ∞ F := ((contDiff_const.mul hp).pow n).mul hf
    have hFc : HasCompactSupport F := hc.mul_left
    simp only [infraredDirectionalJet, ih]
    funext x
    rw [shellInverseFourierInterpolation_directional hF.continuous hFc]
    congr 1
    funext q
    dsimp [F]
    ring

/-- Arbitrary coordinate derivatives of the actual continuous interpolation. -/
theorem shellInverseFourierInterpolation_multiPartial {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (a b : ℕ) :
    shellMultiPartial (shellInverseFourierInterpolation f) (a, b) =
      shellInverseFourierInterpolation (fun q => infraredMomentumPower a b q * f q) := by
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  rw [shellInverseFourierInterpolation_directionalJet hf hc (0, 1) b]
  let F := fun q : ℝ × ℝ =>
    (Complex.I * (momentumPairing q (0, 1) : ℂ)) ^ b * f q
  have hp : ContDiff ℝ ∞ (fun q => (momentumPairing q (0, 1) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (momentumPairingCLM.flip (0, 1)).contDiff
  have hF : ContDiff ℝ ∞ F := ((contDiff_const.mul hp).pow b).mul hf
  rw [shellInverseFourierInterpolation_directionalJet hF hc.mul_left (1, 0) a]
  congr 1
  funext q
  simp [F, infraredMomentumPower, momentumPairing, mul_assoc]

end TiltedIsing.Impl.RG
