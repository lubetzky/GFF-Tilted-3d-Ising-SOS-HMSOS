-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
public import TiltedIsing.Impl.RG.InfraredCovarianceCoordinateFourier
import Mathlib.Tactic

/-! # Spatial decay of the fixed-scale adapted outer covariance

The outer-cutoff correction is a smooth compactly supported momentum symbol. Its inverse
Fourier transform therefore has rapid polynomial decay; this is the fixed-scale spatial estimate
for the correction in §5.4.1 [`sec:infrared-scales`].
-/

public section
open MeasureTheory
open scoped FourierTransform ContDiff

namespace TiltedIsing.Impl.RG

private noncomputable def adaptedOuterCovarianceFourierNormalization : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹

private theorem adaptedOuterCovarianceFourierNormalization_pos :
    0 < adaptedOuterCovarianceFourierNormalization := by
  unfold adaptedOuterCovarianceFourierNormalization
  positivity

private theorem adaptedOuterCovariance_fourier_l1_bound
    (D : AdaptedInfraredCutoffData) (flavor : Fin 2) (v : ℝ × ℝ) (n : ℕ) :
    Integrable (fun q : ℝ × ℝ =>
      ‖infraredDirectionalJet v n (adaptedOuterCutoffDifference D flavor) q‖)
      (volume : Measure (ℝ × ℝ)) := by
  exact (infraredDirectionalJet_contDiff v n
    (adaptedOuterCutoffDifference_contDiff D flavor)).continuous.norm
      |>.integrable_of_hasCompactSupport
        (infraredDirectionalJet_hasCompactSupport v n
          (adaptedOuterCutoffDifference_hasCompactSupport D flavor)).norm

private theorem adaptedOuterCovariance_coordinate_moment
    (D : AdaptedInfraredCutoffData) (flavor : Fin 2) (x : ℝ × ℝ) (n : ℕ) :
    |x.1| ^ n * ‖adaptedOuterCutoffCovariance D flavor x‖ ≤
      adaptedOuterCovarianceFourierNormalization *
        max (∫ q : ℝ × ℝ, ‖infraredDirectionalJet (1, 0) n
          (adaptedOuterCutoffDifference D flavor) q‖)
            (∫ q : ℝ × ℝ, ‖infraredDirectionalJet (0, 1) n
          (adaptedOuterCutoffDifference D flavor) q‖) := by
  let m := adaptedOuterCutoffDifference D flavor
  let w : ℝ × ℝ := (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))
  let F := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
    momentumPairingCLM.toLinearMap₁₂ m
  have hFourier := infrared_fourierIntegral_directionalJet
    (adaptedOuterCutoffDifference_contDiff D flavor)
    (adaptedOuterCutoffDifference_hasCompactSupport D flavor) (1, 0) w n
  have hPair : momentumPairing (1, 0) w = -x.1 / (2 * Real.pi) := by
    simp [w, momentumPairing]
  have hnormfactor :
      ‖(2 * Real.pi * Complex.I * (momentumPairing (1, 0) w : ℂ)) ^ n‖ =
        |x.1| ^ n := by
    rw [norm_pow, hPair]
    simp [Complex.norm_mul, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos Real.pi_pos]
    field_simp [Real.pi_ne_zero]
  have hmoment : |x.1| ^ n * ‖F w‖ =
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
          (infraredDirectionalJet (1, 0) n m) w‖ := by
    rw [hFourier, norm_mul, hnormfactor]
  have hbound := VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞
    (volume : Measure (ℝ × ℝ)) momentumPairingCLM.toLinearMap₁₂
      (infraredDirectionalJet (1, 0) n m) w
  have hscale : adaptedOuterCutoffCovariance D flavor x =
      adaptedOuterCovarianceFourierNormalization • F w := by
    rw [adaptedOuterCutoffCovariance, shellInverseFourierInterpolation_eq_scaledFourierIntegral]
    rfl
  rw [hscale, norm_smul, Real.norm_eq_abs,
    abs_of_pos adaptedOuterCovarianceFourierNormalization_pos]
  have hmax : (∫ q : ℝ × ℝ,
      ‖infraredDirectionalJet (1, 0) n m q‖) ≤
      max (∫ q : ℝ × ℝ, ‖infraredDirectionalJet (1, 0) n m q‖)
          (∫ q : ℝ × ℝ, ‖infraredDirectionalJet (0, 1) n m q‖) := le_max_left _ _
  calc
    |x.1| ^ n * (adaptedOuterCovarianceFourierNormalization * ‖F w‖) =
        adaptedOuterCovarianceFourierNormalization * (|x.1| ^ n * ‖F w‖) := by ring
    _ = adaptedOuterCovarianceFourierNormalization *
        ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ (infraredDirectionalJet (1, 0) n m) w‖ :=
        congrArg (fun z => adaptedOuterCovarianceFourierNormalization * z) hmoment
    _ ≤ adaptedOuterCovarianceFourierNormalization *
        ∫ q : ℝ × ℝ, ‖infraredDirectionalJet (1, 0) n m q‖ :=
        mul_le_mul_of_nonneg_left hbound
          (le_of_lt adaptedOuterCovarianceFourierNormalization_pos)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax
      (le_of_lt adaptedOuterCovarianceFourierNormalization_pos)

private theorem adaptedOuterCovariance_coordinate_moment_right
    (D : AdaptedInfraredCutoffData) (flavor : Fin 2) (x : ℝ × ℝ) (n : ℕ) :
    |x.2| ^ n * ‖adaptedOuterCutoffCovariance D flavor x‖ ≤
      adaptedOuterCovarianceFourierNormalization *
        max (∫ q : ℝ × ℝ, ‖infraredDirectionalJet (1, 0) n
          (adaptedOuterCutoffDifference D flavor) q‖)
            (∫ q : ℝ × ℝ, ‖infraredDirectionalJet (0, 1) n
          (adaptedOuterCutoffDifference D flavor) q‖) := by
  let m := adaptedOuterCutoffDifference D flavor
  let w : ℝ × ℝ := (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))
  let F := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
    momentumPairingCLM.toLinearMap₁₂ m
  have hFourier := infrared_fourierIntegral_directionalJet
    (adaptedOuterCutoffDifference_contDiff D flavor)
    (adaptedOuterCutoffDifference_hasCompactSupport D flavor) (0, 1) w n
  have hPair : momentumPairing (0, 1) w = -x.2 / (2 * Real.pi) := by
    simp [w, momentumPairing]
  have hnormfactor :
      ‖(2 * Real.pi * Complex.I * (momentumPairing (0, 1) w : ℂ)) ^ n‖ =
        |x.2| ^ n := by
    rw [norm_pow, hPair]
    simp [Complex.norm_mul, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos Real.pi_pos]
    field_simp [Real.pi_ne_zero]
  have hmoment : |x.2| ^ n * ‖F w‖ =
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
          (infraredDirectionalJet (0, 1) n m) w‖ := by
    rw [hFourier, norm_mul, hnormfactor]
  have hbound := VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞
    (volume : Measure (ℝ × ℝ)) momentumPairingCLM.toLinearMap₁₂
      (infraredDirectionalJet (0, 1) n m) w
  have hscale : adaptedOuterCutoffCovariance D flavor x =
      adaptedOuterCovarianceFourierNormalization • F w := by
    rw [adaptedOuterCutoffCovariance, shellInverseFourierInterpolation_eq_scaledFourierIntegral]
    rfl
  rw [hscale, norm_smul, Real.norm_eq_abs,
    abs_of_pos adaptedOuterCovarianceFourierNormalization_pos]
  have hmax : (∫ q : ℝ × ℝ,
      ‖infraredDirectionalJet (0, 1) n m q‖) ≤
      max (∫ q : ℝ × ℝ, ‖infraredDirectionalJet (1, 0) n m q‖)
          (∫ q : ℝ × ℝ, ‖infraredDirectionalJet (0, 1) n m q‖) := le_max_right _ _
  calc
    |x.2| ^ n * (adaptedOuterCovarianceFourierNormalization * ‖F w‖) =
        adaptedOuterCovarianceFourierNormalization * (|x.2| ^ n * ‖F w‖) := by ring
    _ = adaptedOuterCovarianceFourierNormalization *
        ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ (infraredDirectionalJet (0, 1) n m) w‖ :=
        congrArg (fun z => adaptedOuterCovarianceFourierNormalization * z) hmoment
    _ ≤ adaptedOuterCovarianceFourierNormalization *
        ∫ q : ℝ × ℝ, ‖infraredDirectionalJet (0, 1) n m q‖ :=
        mul_le_mul_of_nonneg_left hbound
          (le_of_lt adaptedOuterCovarianceFourierNormalization_pos)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax
      (le_of_lt adaptedOuterCovarianceFourierNormalization_pos)

/-- A fixed-scale outer correction decays faster than every inverse polynomial in position.
The constants may depend on the derivative order, the adapted chart, and the flavor. -/
theorem adaptedOuterCutoffCovariance_rapidPolynomialDecay
    (D : AdaptedInfraredCutoffData) (flavor : Fin 2) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ × ℝ,
      ‖adaptedOuterCutoffCovariance D flavor x‖ ≤ C / (1 + ‖x‖) ^ n := by
  classical
  let m := adaptedOuterCutoffDifference D flavor
  let I₀ := ∫ q : ℝ × ℝ, ‖m q‖
  let I₁ := ∫ q : ℝ × ℝ, ‖infraredDirectionalJet (1, 0) n m q‖
  let I₂ := ∫ q : ℝ × ℝ, ‖infraredDirectionalJet (0, 1) n m q‖
  let N := adaptedOuterCovarianceFourierNormalization
  let B := N * (I₀ + max I₁ I₂ + 1)
  let C := 2 ^ n * B
  have hN : 0 < N := adaptedOuterCovarianceFourierNormalization_pos
  have hI₀ : Integrable (fun q : ℝ × ℝ => ‖m q‖) := by
    exact (adaptedOuterCutoffDifference_contDiff D flavor).continuous.norm
      |>.integrable_of_hasCompactSupport
        (adaptedOuterCutoffDifference_hasCompactSupport D flavor).norm
  have hI₀_nonneg : 0 ≤ I₀ := by dsimp [I₀]; exact integral_nonneg (fun _ => norm_nonneg _)
  have hI₁_nonneg : 0 ≤ I₁ := by
    dsimp [I₁]
    exact integral_nonneg (fun _ => norm_nonneg _)
  have hI₂_nonneg : 0 ≤ I₂ := by
    dsimp [I₂]
    exact integral_nonneg (fun _ => norm_nonneg _)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x
  let r := ‖x‖
  let w : ℝ × ℝ := (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))
  have hbase : ‖adaptedOuterCutoffCovariance D flavor x‖ ≤ N * I₀ := by
    rw [adaptedOuterCutoffCovariance,
      shellInverseFourierInterpolation_eq_scaledFourierIntegral, norm_smul,
      Real.norm_eq_abs]
    change |adaptedOuterCovarianceFourierNormalization| *
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ m w‖ ≤ N * I₀
    rw [abs_of_pos adaptedOuterCovarianceFourierNormalization_pos]
    change N * ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ m w‖ ≤ N * I₀
    exact mul_le_mul_of_nonneg_left
      (VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞
        (volume : Measure (ℝ × ℝ)) momentumPairingCLM.toLinearMap₁₂ m w) hN.le
  have hmomL := adaptedOuterCovariance_coordinate_moment D flavor x n
  have hmomR := adaptedOuterCovariance_coordinate_moment_right D flavor x n
  have hnorm : r = max |x.1| |x.2| := by simp [r, Prod.norm_def, Real.norm_eq_abs]
  have hCbound : (1 + r) ^ n * ‖adaptedOuterCutoffCovariance D flavor x‖ ≤ C := by
    by_cases hr : r ≤ 1
    · have hpow : (1 + r) ^ n ≤ 2 ^ n := by
        apply pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + r)
        linarith
      calc
        _ ≤ 2 ^ n * (N * I₀) :=
          mul_le_mul hpow hbase (norm_nonneg _) (by positivity)
        _ ≤ C := by
          dsimp [C, B]
          have hinner : I₀ ≤ I₀ + max I₁ I₂ + 1 := by
            have hmax : 0 ≤ max I₁ I₂ := le_trans hI₁_nonneg (le_max_left _ _)
            linarith
          have hbudget := mul_le_mul_of_nonneg_left hinner hN.le
          exact mul_le_mul_of_nonneg_left hbudget (by positivity)
    · have hrgt : 1 < r := lt_of_not_ge hr
      rcases le_total |x.1| |x.2| with hx | hy
      · have hcoordEq : |x.2| = r := by rw [hnorm, max_eq_right hx]
        have hhalf : 1 + r ≤ 2 * r := by linarith
        have hpow : (1 + r) ^ n ≤ 2 ^ n * r ^ n := by
          calc
            _ ≤ (2 * r) ^ n := pow_le_pow_left₀ (by positivity) hhalf n
            _ = 2 ^ n * r ^ n := by rw [mul_pow]
        calc
          _ ≤ (2 ^ n * r ^ n) * ‖adaptedOuterCutoffCovariance D flavor x‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = 2 ^ n * (|x.2| ^ n * ‖adaptedOuterCutoffCovariance D flavor x‖) := by
            rw [← hcoordEq]
            ring
          _ ≤ 2 ^ n * (N * max I₁ I₂) :=
            mul_le_mul_of_nonneg_left hmomR (by positivity)
          _ ≤ C := by
            dsimp [C, B]
            have hinner : max I₁ I₂ ≤ I₀ + max I₁ I₂ + 1 := by
              linarith [hI₀_nonneg]
            have hbudget := mul_le_mul_of_nonneg_left hinner hN.le
            exact mul_le_mul_of_nonneg_left hbudget (by positivity)
      · have hcoordEq : |x.1| = r := by rw [hnorm, max_eq_left hy]
        have hhalf : 1 + r ≤ 2 * r := by linarith
        have hpow : (1 + r) ^ n ≤ 2 ^ n * r ^ n := by
          calc
            _ ≤ (2 * r) ^ n := pow_le_pow_left₀ (by positivity) hhalf n
            _ = 2 ^ n * r ^ n := by rw [mul_pow]
        calc
          _ ≤ (2 ^ n * r ^ n) * ‖adaptedOuterCutoffCovariance D flavor x‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = 2 ^ n * (|x.1| ^ n * ‖adaptedOuterCutoffCovariance D flavor x‖) := by
            rw [← hcoordEq]
            ring
          _ ≤ 2 ^ n * (N * max I₁ I₂) :=
            mul_le_mul_of_nonneg_left hmomL (by positivity)
          _ ≤ C := by
            dsimp [C, B]
            have hinner : max I₁ I₂ ≤ I₀ + max I₁ I₂ + 1 := by
              linarith [hI₀_nonneg]
            have hbudget := mul_le_mul_of_nonneg_left hinner hN.le
            exact mul_le_mul_of_nonneg_left hbudget (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < (1 + ‖x‖) ^ n)).2
  simpa [r, C, mul_comm] using hCbound

end TiltedIsing.Impl.RG
