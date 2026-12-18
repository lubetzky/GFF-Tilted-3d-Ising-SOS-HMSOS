-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceRemainderSymbolJets
public import TiltedIsing.Impl.RG.InfraredCovarianceGramRemainder
import Mathlib.Tactic

/-! # Fourier decay and exact scaling of the comparison symbol -/

public section
open MeasureTheory
open scoped FourierTransform ContDiff
namespace TiltedIsing.Impl.RG

/-- The actual rescaled comparison symbol is globally smooth. -/
theorem rescaledShellMultiplierRemainder_contDiff (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) : ContDiff ℝ ∞ (rescaledShellMultiplierRemainder D j flavor) := by
  have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => infraredScale D j • q) :=
    contDiff_id.const_smul _
  exact ((shellMultiplier_contDiff D j flavor).comp hmap).sub
    ((linearShellMultiplier_contDiff D j flavor).comp hmap)

/-- Uniform Fourier decay of the actual source comparison symbol `b_j`. -/
theorem rescaledShellMultiplierRemainder_uniform_fourier_decay (D : InfraredShellData) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ (rescaledShellMultiplierRemainder D j flavor) w‖ ≤
          C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨A, B, hA, hB, hb⟩ := rescaledShellMultiplierRemainder_uniform_coordinate_jets D
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) 2) (isCompact_closedBall _ _) A B hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro j flavor w
  apply hdec _ (rescaledShellMultiplierRemainder_contDiff D j flavor)
  · intro q hq
    have hmem : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2 := by
      by_contra hn
      exact hq (rescaledShellMultiplierRemainder_eq_zero_of_not_mem_common_annulus D j flavor q hn)
    simpa only [Metric.mem_closedBall, dist_zero_right] using (momentumProductNorm_le q).trans hmem.2
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hb j flavor q n 0
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hb j flavor q 0 n

/-- Continuous inverse Fourier interpolation is complex-linear. -/
theorem shellInverseFourierInterpolation_const_mul (m : ℝ × ℝ → ℂ) (z : ℂ)
    (x : ℝ × ℝ) :
    shellInverseFourierInterpolation (fun q => z * m q) x =
      z * shellInverseFourierInterpolation m x := by
  simp only [shellInverseFourierInterpolation, mul_assoc, integral_const_mul,
    RCLike.real_smul_eq_coe_mul]
  ring

/-- Exact difference formula for the actual continuous covariances. -/
theorem shellCovarianceRemainderInterpolation_eq_inverseFourier (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) (x : ℝ × ℝ) :
    shellCovarianceRemainderInterpolation D j flavor x =
      shellInverseFourierInterpolation
        (fun q => shellMultiplier D j flavor q - linearShellMultiplier D j flavor q) x := by
  have hint (f : ℝ × ℝ → ℂ) (hf : Integrable f) :
      Integrable (fun q => f q * Complex.exp (Complex.I * (momentumPairing q x : ℂ))) := by
    apply hf.mul_bdd
    · unfold momentumPairing; fun_prop
    · filter_upwards with q
      exact (Complex.norm_exp_I_mul_ofReal _).le
  simp only [shellCovarianceRemainderInterpolation, shellCovarianceInterpolation,
    linearShellCovarianceInterpolation, shellInverseFourierInterpolation, sub_mul, ← Measure.volume_eq_prod]
  rw [integral_sub (hint _ (shellMultiplier_integrable D j flavor))
    (hint _ (linearShellMultiplier_integrable D j flavor)), smul_sub]

/-- The source remainder has the exact `s_j²` normalization. -/
theorem shellCovarianceRemainderInterpolation_eq_rescaled (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (x : ℝ × ℝ) :
    shellCovarianceRemainderInterpolation D j flavor x =
      (infraredScale D j : ℂ) ^ 2 * shellInverseFourierInterpolation
        (rescaledShellMultiplierRemainder D j flavor) (infraredScale D j • x) := by
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  rw [shellCovarianceRemainderInterpolation_eq_inverseFourier,
    shellInverseFourierInterpolation_rescale _ _ hs]
  have he : (fun q => (infraredScale D j : ℂ) *
      (shellMultiplier D j flavor (infraredScale D j • q) -
        linearShellMultiplier D j flavor (infraredScale D j • q))) =
      fun q => (infraredScale D j : ℂ) * rescaledShellMultiplierRemainder D j flavor q := rfl
  rw [he, shellInverseFourierInterpolation_const_mul]
  ring

/-- Uniform stretched-exponential bound for the actual comparison shell
covariance, at derivative order zero and on the entire real interpolation. -/
theorem shellCovarianceRemainderInterpolation_uniform_bound_zero (D : InfraredShellData) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor x,
      ‖shellCovarianceRemainderInterpolation D j flavor x‖ ≤
        C * infraredScale D j ^ 2 *
          Real.exp (-c * Real.sqrt (infraredScale D j * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := rescaledShellMultiplierRemainder_uniform_fourier_decay D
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
  rw [shellCovarianceRemainderInterpolation_eq_rescaled,
    shellInverseFourierInterpolation_eq_scaledFourierIntegral,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, norm_smul,
    Real.norm_eq_abs, abs_of_pos hN]
  change s ^ 2 * (N * ‖VectorFourier.fourierIntegral 𝐞
    (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
    momentumPairingCLM.toLinearMap₁₂ (rescaledShellMultiplierRemainder D j flavor) w‖) ≤ _
  calc
    _ ≤ s ^ 2 * (N * (C * Real.exp (-c * Real.sqrt ‖w‖))) := by gcongr; exact hb j flavor w
    _ ≤ s ^ 2 * (N * (C * Real.exp (-(c / Real.sqrt B) * Real.sqrt (s * momentumNorm x)))) := by gcongr
    _ = _ := by ring

end TiltedIsing.Impl.RG
