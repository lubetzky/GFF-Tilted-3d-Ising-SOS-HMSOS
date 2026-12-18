-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialInterpolation
import Mathlib.Tactic

/-! # Scale powers for actual spatial derivatives (the proof of Lemma 5.18 [`lem:infrared-covariance`]) -/

public section
open MeasureTheory
open scoped ContDiff FourierTransform
namespace TiltedIsing.Impl.RG

/-- A momentum monomial is homogeneous of its total degree. -/
theorem infraredMomentumPower_smul (a b : ℕ) (s : ℝ) (q : ℝ × ℝ) :
    infraredMomentumPower a b (s • q) =
      (s : ℂ) ^ (a + b) * infraredMomentumPower a b q := by
  simp only [infraredMomentumPower, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Complex.ofReal_mul, pow_add]
  ring

/-- Exact dilation of the inverse transform after momentum multiplication. -/
theorem shellInverseFourierInterpolation_momentum_rescale
    (f : ℝ × ℝ → ℂ) (s : ℝ) (hs : 0 < s) (a b : ℕ) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation (fun q => infraredMomentumPower a b q * f q) x =
      (s : ℂ) ^ (2 + (a + b)) * shellInverseFourierInterpolation
        (fun q => infraredMomentumPower a b q * f (s • q)) (s • x) := by
  rw [shellInverseFourierInterpolation_rescale _ s hs]
  have heq : (fun q => (s : ℂ) * (infraredMomentumPower a b (s • q) * f (s • q))) =
      fun q => (s : ℂ) ^ (1 + (a + b)) * (infraredMomentumPower a b q * f (s • q)) := by
    funext q
    rw [infraredMomentumPower_smul]
    ring
  rw [heq, shellInverseFourierInterpolation_const_mul]
  ring

/-- Each actual nonlinear spatial derivative gains one scale per derivative. -/
theorem shellCovarianceInterpolation_multiPartial_rescale
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) (a b : ℕ) (x : ℝ × ℝ) :
    shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b) x =
      (infraredScale D j : ℂ) ^ (1 + (a + b)) * shellInverseFourierInterpolation
        (fun q => infraredMomentumPower a b q * rescaledShellMultiplier D j flavor q)
        (infraredScale D j • x) := by
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  change shellMultiPartial (shellInverseFourierInterpolation (shellMultiplier D j flavor)) (a, b) x = _
  rw [shellInverseFourierInterpolation_multiPartial (shellMultiplier_contDiff D j flavor)
    (shellMultiplier_hasCompactSupport D j flavor),
    shellInverseFourierInterpolation_momentum_rescale _ _ hs]
  have heq : (fun q => infraredMomentumPower a b q * rescaledShellMultiplier D j flavor q) =
      fun q => (infraredScale D j : ℂ) *
        (infraredMomentumPower a b q * shellMultiplier D j flavor (infraredScale D j • q)) := by
    funext q
    change infraredMomentumPower a b q * ((infraredScale D j : ℂ) *
      shellMultiplier D j flavor (infraredScale D j • q)) = _
    ring
  rw [heq, shellInverseFourierInterpolation_const_mul]
  ring

/-- Each actual comparison spatial derivative gains one scale per derivative. -/
theorem shellCovarianceRemainderInterpolation_multiPartial_rescale
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) (a b : ℕ) (x : ℝ × ℝ) :
    shellMultiPartial (shellCovarianceRemainderInterpolation D j flavor) (a, b) x =
      (infraredScale D j : ℂ) ^ (2 + (a + b)) * shellInverseFourierInterpolation
        (fun q => infraredMomentumPower a b q * rescaledShellMultiplierRemainder D j flavor q)
        (infraredScale D j • x) := by
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have heq : shellCovarianceRemainderInterpolation D j flavor =
      shellInverseFourierInterpolation (fun q => shellMultiplier D j flavor q - linearShellMultiplier D j flavor q) := by
    funext y; exact shellCovarianceRemainderInterpolation_eq_inverseFourier D j flavor y
  rw [heq, shellInverseFourierInterpolation_multiPartial
    ((shellMultiplier_contDiff D j flavor).sub (linearShellMultiplier_contDiff D j flavor))
    ((shellMultiplier_hasCompactSupport D j flavor).sub (linearShellMultiplier_hasCompactSupport D j flavor)),
    shellInverseFourierInterpolation_momentum_rescale _ _ hs]
  rfl

/-- Conversion from normalized Fourier decay to the Euclidean source bound,
with an arbitrary prefactor scale power. -/
theorem infrared_scaledInverse_bound {f : ℝ × ℝ → ℂ} {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (hb : ∀ w, ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
      momentumPairingCLM.toLinearMap₁₂ f w‖ ≤ C * Real.exp (-c * Real.sqrt ‖w‖))
    (s : ℝ) (hs : 0 < s) (n : ℕ) (x : ℝ × ℝ) :
    ‖(s : ℂ) ^ n * shellInverseFourierInterpolation f (s • x)‖ ≤
      (((2 * Real.pi) ^ 2)⁻¹ * C) * s ^ n *
        Real.exp (-(c / Real.sqrt (2 * Real.pi * Real.sqrt 2)) * Real.sqrt (s * momentumNorm x)) := by
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let B : ℝ := 2 * Real.pi * Real.sqrt 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let w : ℝ × ℝ := (-(s • x).1 / (2 * Real.pi), -(s • x).2 / (2 * Real.pi))
  have hw : ‖w‖ = s / (2 * Real.pi) * ‖x‖ := by
    have heq : w = (-s / (2 * Real.pi)) • x := by
      ext <;> simp [w, div_mul_eq_mul_div]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have harg : (s * momentumNorm x) / B ≤ ‖w‖ := by
    rw [hw, div_le_iff₀ hB]
    have h := mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm x) hs.le
    dsimp [B]
    calc
      s * momentumNorm x ≤ s * (Real.sqrt 2 * ‖x‖) := h
      _ = (s / (2 * Real.pi) * ‖x‖) * (2 * Real.pi * Real.sqrt 2) := by field_simp
  have hexp : Real.exp (-c * Real.sqrt ‖w‖) ≤
      Real.exp (-(c / Real.sqrt B) * Real.sqrt (s * momentumNorm x)) := by
    apply Real.exp_le_exp.mpr
    have hroot := Real.sqrt_le_sqrt harg
    rw [Real.sqrt_div (mul_nonneg hs.le (momentumNorm_nonneg x))] at hroot
    have h := mul_le_mul_of_nonneg_left hroot hc.le
    calc
      -c * Real.sqrt ‖w‖ ≤ -(c * (Real.sqrt (s * momentumNorm x) / Real.sqrt B)) := by nlinarith only [h]
      _ = _ := by ring
  rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, norm_smul,
    Real.norm_eq_abs, abs_of_pos hN]
  change s ^ n * (N * ‖VectorFourier.fourierIntegral 𝐞
    (volume : Measure (ℝ × ℝ)) momentumPairingCLM.toLinearMap₁₂ f w‖) ≤ _
  calc
    _ ≤ s ^ n * (N * (C * Real.exp (-c * Real.sqrt ‖w‖))) := by gcongr; exact hb w
    _ ≤ s ^ n * (N * (C * Real.exp (-(c / Real.sqrt B) * Real.sqrt (s * momentumNorm x)))) := by gcongr
    _ = _ := by ring

end TiltedIsing.Impl.RG
