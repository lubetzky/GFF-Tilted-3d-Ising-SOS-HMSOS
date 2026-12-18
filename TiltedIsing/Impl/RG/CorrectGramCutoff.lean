-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CorrectGramMomentum
public import TiltedIsing.Impl.RG.CorrectGramTradeoff
import Mathlib.Tactic

/-! # Actual cutoff covariance in the direct-sum Gram construction

See the proof of Lemma 5.9 [`lem:correct-gram`]. The ordinary multiplier and the interior transformed
multiplier are the source objects, and share one white vector family.
-/

public section
open MeasureTheory
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

theorem correctGramFastMultiplier_integrable (D : FirstIntegrationCutoff) :
    Integrable (firstIntegrationFastMultiplier D) fatPatternMomentumMeasure := by
  apply (fatPatternReciprocal_integrable D.weights).norm.mono'
    (show AEStronglyMeasurable (firstIntegrationFastMultiplier D) fatPatternMomentumMeasure from by
      have hchi := D.chi_smooth.continuous
      exact (show Measurable (firstIntegrationFastMultiplier D) from by
        fun_prop [firstIntegrationFastMultiplier, kasteleynSymbol]).aestronglyMeasurable)
  filter_upwards [] with k
  rw [firstIntegrationFastMultiplier, div_eq_mul_inv, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (D.chi_range k).2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(D.chi_range k).1])

/-- Ordinary Gram norms are bounded by the free Green constant, uniformly
over all allowed first-integration cutoffs. -/
theorem correctGramFastMultiplier_integral_le (D : FirstIntegrationCutoff) :
    (∫ k, ‖firstIntegrationFastMultiplier D k‖ ∂fatPatternMomentumMeasure) ≤
      fatPatternGramConstant D.weights := by
  apply integral_mono_ae (correctGramFastMultiplier_integrable D).norm
    (fatPatternReciprocal_integrable D.weights).norm
  filter_upwards [] with k
  rw [firstIntegrationFastMultiplier, div_eq_mul_inv, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (D.chi_range k).2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(D.chi_range k).1])

/-- A single pair of ordinary Fourier Gram families for the actual fast
kernel, with the orientation white-first required by the source proof. -/
theorem correctGramFastKernel_gram (D : FirstIntegrationCutoff) :
    ∃ A B : (ℤ × ℤ) → Lp ℂ 2 fatPatternMomentumMeasure,
      (∀ x y, ⟪A y, B x⟫_ℂ = firstIntegrationFastKernel D (x - y)) ∧
      (∀ y, ‖A y‖ ≤ Real.sqrt (1 + fatPatternGramConstant D.weights)) ∧
      (∀ x, ‖B x‖ ≤ Real.sqrt (1 + fatPatternGramConstant D.weights)) := by
  obtain ⟨A, B, hinner, hA, hB⟩ := infraredGram_representation (correctGramFastMultiplier_integrable D)
  refine ⟨fun y => A (-((y.1 : ℝ), (y.2 : ℝ))),
    fun x => B (-((x.1 : ℝ), (x.2 : ℝ))), ?_, ?_, ?_⟩
  · intro x y
    rw [← hinner, firstIntegrationFastKernel, normalizedFourierInverse_eq_momentumIntegral]
    apply integral_congr_ae
    filter_upwards [] with k
    congr 2
    simp [momentumPairing]
    push_cast
    ring
  · intro y
    apply (Real.le_sqrt (norm_nonneg _) (by linarith [fatPatternGramConstant_nonneg D.weights])).mpr
    rw [hA]
    linarith [correctGramFastMultiplier_integral_le D]
  · intro x
    apply (Real.le_sqrt (norm_nonneg _) (by linarith [fatPatternGramConstant_nonneg D.weights])).mpr
    rw [hB]
    linarith [correctGramFastMultiplier_integral_le D]

/-- The ordinary and interior actual kernels have a simultaneous Gram
representation with the source's white/interior/ordinary norm tradeoff. -/
theorem correctGramCutoff_ordinaryInterior (D : FirstIntegrationCutoff) (u : ℝ) (hu : 0 < u) :
    ∃ W O I : (ℤ × ℤ) → WithLp 2
      (Lp ℂ 2 fatPatternMomentumMeasure × Lp ℂ 2 fatPatternMomentumMeasure),
      (∀ x y, ⟪W y, O x⟫_ℂ = firstIntegrationFastKernel D (x - y)) ∧
      (∀ x y, ⟪W y, I x⟫_ℂ = correctFastCovarianceKernel D x y) ∧
      (∀ y, ‖W y‖ ≤ Real.sqrt (1 + u ^ 2)) ∧
      (∀ x, ‖I x‖ ≤ 1) ∧
      (∀ x, ‖O x‖ ≤ (1 + fatPatternGramConstant D.weights) / u) := by
  obtain ⟨A, B, hinner, hA, hB⟩ := correctGramFastKernel_gram D
  obtain ⟨W, O, I, ho, hi, hw, hI, hO⟩ := correctGram_directSum_tradeoff
    (fun y => (correctGramCharacter_memLp y).toLp (correctGramCharacter y))
    (fun x => (correctGramInterior_memLp D x).toLp
      (fun k => correctGramCharacter x k * ((1 - D.chi k : ℝ) : ℂ))) A B
    (1 + fatPatternGramConstant D.weights) (by linarith [fatPatternGramConstant_nonneg D.weights]) u hu
    (fun y => (correctGramCharacter_toLp_norm y).le) (correctGramInterior_toLp_norm D) hA hB
  exact ⟨W, O, I, fun x y => (ho x y).trans (hinner x y),
    fun x y => (hi x y).trans (correctGramInterior_inner D x y), hw, hI, hO⟩

end TiltedIsing.Impl.RG
