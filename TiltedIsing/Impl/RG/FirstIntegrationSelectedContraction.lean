-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchMatrix
public import TiltedIsing.Impl.RG.CorrectGramCutoff
import Mathlib.Tactic

/-! # Actual neighbor contraction of a transformed field

§5.3 [`sec:first-integration`]. This module identifies the finite sum of ordinary fast
contractions with the Fourier-defined `K g₀`; it is not a new definition
of that finite sum. The nonlocal cutoff term is retained.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

theorem selectedPatchCharacter_add (x y : ℤ × ℤ) (k : ℝ × ℝ) :
    correctGramCharacter (x + y) k = correctGramCharacter x k * correctGramCharacter y k := by
  unfold correctGramCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, Complex.ofReal_add]
  push_cast
  ring

theorem selectedPatchCharacter_symbol (w : LiquidHoneycombWeights) (k : ℝ × ℝ) :
    ∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
      correctGramCharacter (![ (0,0), (1,0), (0,1)] r) k = kasteleynSymbol w k := by
  simp [Fin.sum_univ_three, fatPatternSymbolWeight, correctGramCharacter, kasteleynSymbol]

theorem selectedPatchFast_character_integrable (D : FirstIntegrationCutoff) (x : ℤ × ℤ) :
    Integrable (fun k => firstIntegrationFastMultiplier D k * correctGramCharacter x k)
      fatPatternMomentumMeasure := by
  apply (correctGramFastMultiplier_integrable D).mul_bdd
    (show AEStronglyMeasurable (correctGramCharacter x) fatPatternMomentumMeasure from by
      fun_prop [correctGramCharacter])
  exact Filter.Eventually.of_forall (fun k => (correctGramCharacter_norm x k).le)

/-- The actual three-neighbor sum of fast contractions is `K g₀`,
and hence the identity minus the Fourier cutoff kernel. -/
theorem firstIntegrationSelectedPatch_neighbor_contraction (D : FirstIntegrationCutoff)
    (x y : ℤ × ℤ) :
    (∑ r : Fin 3, (fatPatternSymbolWeight D.weights r : ℂ) *
      firstIntegrationFastKernel D (fatPatternSymbolNeighbor x r - y)) =
      latticeKroneckerDelta (x - y) - cutoffFourierKernel D (x - y) := by
  let o : Fin 3 → ℤ × ℤ := ![(0,0),(1,0),(0,1)]
  have hneighbor (r : Fin 3) : fatPatternSymbolNeighbor x r - y = (x - y) + o r := by
    fin_cases r <;> simp [fatPatternSymbolNeighbor, o] <;> abel
  have hphase (r : Fin 3) (k : ℝ × ℝ) :
      correctGramCharacter (fatPatternSymbolNeighbor x r - y) k =
        correctGramCharacter (x - y) k * correctGramCharacter (o r) k := by
    rw [hneighbor, selectedPatchCharacter_add]
  have hlinear (r : Fin 3) :
      (fatPatternSymbolWeight D.weights r : ℂ) *
        firstIntegrationFastKernel D (fatPatternSymbolNeighbor x r - y) =
      ∫ k, (fatPatternSymbolWeight D.weights r : ℂ) *
        (firstIntegrationFastMultiplier D k *
          correctGramCharacter (fatPatternSymbolNeighbor x r - y) k)
        ∂fatPatternMomentumMeasure := by
    rw [firstIntegrationFastKernel, normalizedFourierInverse_eq_momentumIntegral,
      integral_const_mul]
    rfl
  have hsum : (∑ r : Fin 3, (fatPatternSymbolWeight D.weights r : ℂ) *
      firstIntegrationFastKernel D (fatPatternSymbolNeighbor x r - y)) =
      correctFastCovarianceKernel D x y := by
    simp_rw [hlinear]
    rw [← integral_finsetSum _ (fun r _ =>
      (selectedPatchFast_character_integrable D _).const_mul _)]
    rw [correctFastCovarianceKernel, normalizedFourierInverse_eq_momentumIntegral]
    apply integral_congr_ae
    filter_upwards [] with k
    simp_rw [hphase]
    have hs := selectedPatchCharacter_symbol D.weights k
    change (∑ r : Fin 3, _ * (_ * (_ * _))) = _
    calc
      _ = (∑ r : Fin 3, (fatPatternSymbolWeight D.weights r : ℂ) *
          correctGramCharacter (o r) k) *
          firstIntegrationFastMultiplier D k * correctGramCharacter (x - y) k := by
        simp_rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = _ := by rw [hs]; rfl
  rw [hsum, correctFastCovariance_kernel]
  rfl

end TiltedIsing.Impl.RG
