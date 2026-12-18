-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CorrectGramNode
import Mathlib.Tactic

/-! # Cutoff-uniform Gram constant for the first parameter choice

Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]: the Gram constant depends only on the liquid weights,
so the actual cutoff may be supplied after choosing its radius.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace TensorProduct
namespace TiltedIsing.Impl.RG

/-- Explicit weight-only constant in the actual Gram representation. -/
theorem firstParameters_uniformGram (D : FirstIntegrationCutoff) :
    ∀ u : ℝ, 0 < u →
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
        CorrectGramRepresentation D (3*(1+fatPatternGramConstant D.weights)) u W B ∧
          CorrectGramDecorations D W B := by
  let C₀ := 1 + fatPatternGramConstant D.weights
  have hC₀ : 0 < C₀ := by dsimp [C₀]; linarith [fatPatternGramConstant_nonneg D.weights]
  intro u hu
  obtain ⟨W, O, I, ho, hi, hw, hI, hO⟩ := correctGramCutoff_ordinaryInterior D u hu
  let B : CorrectGramBlackForm → CorrectGramSpace := fun form =>
    match form with
    | .ordinary x => O x
    | .interior x => I x
    | .restricted x s => ∑ r ∈ s, (fatPatternSymbolWeight D.weights r : ℂ) • O (fatPatternSymbolNeighbor x r)
    | .combination x c _ => ∑ r, c r • O (x r)
  have hinner (form y) : correctGramCovariance D form y = ⟪W y, B form⟫_ℂ := by
    cases form with
    | ordinary x => exact (ho x y).symm
    | interior x => exact (hi x y).symm
    | restricted x s =>
      simp only [correctGramCovariance, B, inner_sum, inner_smul_right, ho]
    | combination x c hc =>
      simp only [correctGramCovariance, B, inner_sum, inner_smul_right, ho]
  refine ⟨W, B, ⟨hinner, hw, ?_⟩, ?_⟩
  · intro form
    cases form with
    | ordinary x =>
      change ‖O x‖ ≤ 3 * C₀ / u
      have hbound := hO x
      change ‖O x‖ ≤ C₀ / u at hbound
      calc
        _ ≤ C₀ / u := hbound
        _ ≤ 3 * C₀ / u := by rw [mul_div_assoc]; nlinarith [div_pos hC₀ hu]
    | interior x => exact hI x
    | restricted x s =>
      change ‖∑ r ∈ s, (fatPatternSymbolWeight D.weights r : ℂ) • O (fatPatternSymbolNeighbor x r)‖ ≤ 3 * C₀ / u
      calc
        _ ≤ ∑ r ∈ s, ‖(fatPatternSymbolWeight D.weights r : ℂ) • O (fatPatternSymbolNeighbor x r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ s, C₀ / u := by
          apply Finset.sum_le_sum
          intro r _
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (fatPatternSymbolWeight_bounds D.weights r).1]
          calc
            _ ≤ 1 * ‖O (fatPatternSymbolNeighbor x r)‖ :=
              mul_le_mul_of_nonneg_right (fatPatternSymbolWeight_bounds D.weights r).2 (norm_nonneg _)
            _ ≤ C₀ / u := by simpa using hO _
        _ ≤ 3 * C₀ / u := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hs : s.card ≤ 3 := by simpa using s.card_le_univ
          calc
            _ ≤ 3 * (C₀ / u) := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (div_pos hC₀ hu).le
            _ = _ := by ring
    | combination x c hc =>
      change ‖∑ r, c r • O (x r)‖ ≤ 3 * C₀ / u
      calc
        _ ≤ ∑ r, ‖c r • O (x r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r : Fin 3, C₀ / u := by
          apply Finset.sum_le_sum
          intro r _
          rw [norm_smul]
          calc
            _ ≤ 1 * ‖O (x r)‖ := mul_le_mul_of_nonneg_right (hc r) (norm_nonneg _)
            _ ≤ C₀ / u := by simpa using hO (x r)
        _ = 3 * C₀ / u := by simp; ring
  · refine ⟨?_, ?_⟩
    · intro X Y r c x y
      exact hinner _ _
    · intro E _ _ a b ha hb
      obtain ⟨ht, hwa, hbb⟩ := correctGram_unitLabels W B a b ha hb
      exact ⟨fun form y => by rw [ht, ← hinner], hwa, hbb⟩

end TiltedIsing.Impl.RG
