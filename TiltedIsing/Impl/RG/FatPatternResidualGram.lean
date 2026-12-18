-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsCore
public import TiltedIsing.Impl.RG.InfraredCovarianceGram
import Mathlib.Tactic

/-! # Fourier Gram vectors for the free Green kernel

Infrastructure for `prop:fat_pattern#residual-gram-bound`, the proof of Proposition 5.5 [`prop:fat_pattern`].
The symbol and Green kernel below are the frozen source objects. Their
simple-zero integrability is supplied by the unconditional theorem.
-/

public section
open MeasureTheory
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Normalized Lebesgue measure on the source momentum square. -/
@[expose] noncomputable def fatPatternMomentumMeasure : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
    (volume.prod volume).restrict momentumSquare

/-- The source constant `C₀ = ∫|μ|⁻¹ dk/(2π)²`, the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
@[expose] noncomputable def fatPatternGramConstant (w : LiquidHoneycombWeights) : ℝ :=
  ∫ k, ‖(kasteleynSymbol w k)⁻¹‖ ∂fatPatternMomentumMeasure

theorem fatPatternReciprocal_integrable (w : LiquidHoneycombWeights) :
    Integrable (fun k => (kasteleynSymbol w k)⁻¹) fatPatternMomentumMeasure := by
  exact (kasteleynReciprocal_integrableOn_momentumSquare w).smul_measure
    (by finiteness)

theorem fatPatternGramConstant_nonneg (w : LiquidHoneycombWeights) :
    0 ≤ fatPatternGramConstant w := integral_nonneg (fun _ => norm_nonneg _)

theorem freeGreenKernel_eq_normalized_integral (w : LiquidHoneycombWeights) (x : ℤ × ℤ) :
    freeGreenKernel w x = ∫ k, (kasteleynSymbol w k)⁻¹ *
      Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))
        ∂fatPatternMomentumMeasure := by
  have hs : MeasurableSet momentumSquare := measurableSet_Icc.prod measurableSet_Icc
  have he : freeGreenKernelIntegrand w x = momentumSquare.indicator
      (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹ *
        Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))) := by
    funext k
    by_cases hk : k ∈ momentumSquare
    · by_cases hz : kasteleynSymbol w k = 0
      · simp [freeGreenKernelIntegrand, hk, hz]
      · simp [freeGreenKernelIntegrand, hk, hz, kasteleynReciprocal]
    · simp [freeGreenKernelIntegrand, hk]
  rw [freeGreenKernel, he, integral_indicator hs]
  rw [fatPatternMomentumMeasure, integral_smul_measure]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- The actual Fourier Green kernel admits equal-modulus `L²` Gram
vectors; both squared norms are exactly the source constant `C₀`.
This is the representation printed in the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
theorem fatPatternFreeGreen_gram (w : LiquidHoneycombWeights) :
    ∃ A B : (ℤ × ℤ) → Lp ℂ 2 fatPatternMomentumMeasure,
      (∀ x y, freeGreenKernel w (x - y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 = fatPatternGramConstant w) ∧
      (∀ y, ‖B y‖ ^ 2 = fatPatternGramConstant w) := by
  obtain ⟨A, B, hinner, hA, hB⟩ := infraredGram_representation (fatPatternReciprocal_integrable w)
  refine ⟨fun x => A ((x.1 : ℝ), (x.2 : ℝ)),
    fun y => B ((y.1 : ℝ), (y.2 : ℝ)), ?_, ?_, ?_⟩
  · intro x y
    rw [freeGreenKernel_eq_normalized_integral, ← hinner]
    apply integral_congr_ae
    filter_upwards [] with k
    congr 2
    simp [momentumPairing]
  · intro x
    exact hA _
  · intro y
    exact hB _

end TiltedIsing.Impl.RG
