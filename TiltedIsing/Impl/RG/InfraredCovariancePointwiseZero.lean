-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceShellScaling
import Mathlib.Tactic

/-! # Order-zero nonlinear infrared covariance estimate

This is the first bound of Lemma 5.18 [`lem:infrared-covariance`] at derivative order zero, for the
actual unphased continuous interpolation and the source Euclidean norm.
-/

public section
open scoped FourierTransform
namespace TiltedIsing.Impl.RG

/-- Uniform stretched-exponential bound for the actual nonlinear shell
covariance, at derivative order zero and on the entire real interpolation. -/
theorem shellCovarianceInterpolation_uniform_bound_zero (D : InfraredShellData) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor x,
      ‖shellCovarianceInterpolation D j flavor x‖ ≤
        C * infraredScale D j *
          Real.exp (-c * Real.sqrt (infraredScale D j * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := rescaledShellMultiplier_uniform_fourier_decay D
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let B : ℝ := 2 * Real.pi * Real.sqrt 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨N * C, c / Real.sqrt B, mul_pos hN hC,
    div_pos hc (Real.sqrt_pos.mpr hB), ?_⟩
  intro j flavor x
  let s := infraredScale D j
  have hs : 0 < s := by dsimp [s, infraredScale]; exact div_pos D.dStar.property (by positivity)
  let w : ℝ × ℝ := (-(s • x).1 / (2 * Real.pi), -(s • x).2 / (2 * Real.pi))
  have hw : ‖w‖ = s / (2 * Real.pi) * ‖x‖ := by
    have heq : w = (-s / (2 * Real.pi)) • x := by
      ext <;> simp [w, div_mul_eq_mul_div, mul_div_assoc]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have harg : (s * momentumNorm x) / B ≤ ‖w‖ := by
    rw [hw, div_le_iff₀ hB]
    have h := mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm x) hs.le
    dsimp [B]
    calc
      s * momentumNorm x ≤ s * (Real.sqrt 2 * ‖x‖) := h
      _ = (s / (2 * Real.pi) * ‖x‖) * (2 * Real.pi * Real.sqrt 2) := by
        field_simp
  have hexp : Real.exp (-c * Real.sqrt ‖w‖) ≤
      Real.exp (-(c / Real.sqrt B) * Real.sqrt (s * momentumNorm x)) := by
    apply Real.exp_le_exp.mpr
    have hroot := Real.sqrt_le_sqrt harg
    rw [Real.sqrt_div (mul_nonneg hs.le (momentumNorm_nonneg x))] at hroot
    have h := mul_le_mul_of_nonneg_left hroot hc.le
    calc
      -c * Real.sqrt ‖w‖ ≤ -(c * (Real.sqrt (s * momentumNorm x) / Real.sqrt B)) := by
        nlinarith only [h]
      _ = _ := by ring
  rw [shellCovarianceInterpolation_eq_rescaled,
    shellInverseFourierInterpolation_eq_scaledFourierIntegral,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, norm_smul,
    Real.norm_eq_abs, abs_of_pos hN]
  change s * (N * ‖VectorFourier.fourierIntegral 𝐞
    (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
    momentumPairingCLM.toLinearMap₁₂ (rescaledShellMultiplier D j flavor) w‖) ≤ _
  calc
    _ ≤ s * (N * (C * Real.exp (-c * Real.sqrt ‖w‖))) := by gcongr; exact hb j flavor w
    _ ≤ s * (N * (C * Real.exp (-(c / Real.sqrt B) * Real.sqrt (s * momentumNorm x)))) := by gcongr
    _ = _ := by ring

end TiltedIsing.Impl.RG
