-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesCorrectGram
public import TiltedIsing.Impl.RG.TorusFirstTreesFatInteriorKernel
import Mathlib.Tactic

/-! # The full fat stencil in the twisted-grid Gram representation

The full stencil multiplies the fast multiplier by the actual liquid
symbol. The resulting grid covariance is paired with the norm-one
interior vector, including grid points at zeros of the liquid symbol
(the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section
namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- The covariance with an interior Fourier vector is the finite grid
average of the (1-\chi_d) multiplier with the two positions paired. -/
theorem torusFirstTrees_interiorGridCovariance_eq_average
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) (x z : ℤ × ℤ) :
    torusFirstStepInteriorGridCovariance D Γ τ x z =
      (((Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
          let q := torusFirstStepGridPoint Γ τ η
          ((1 - D.chi q : ℝ) : ℂ) * correctGramCharacter (x - z) q := by
  unfold torusFirstStepInteriorGridCovariance
  rw [L2.inner_def]
  calc
    _ = ∫ q, ((1 - D.chi q : ℝ) : ℂ) * correctGramCharacter (x - z) q
        ∂torusFirstStepGridMeasure Γ τ := by
      apply integral_congr_ae
      filter_upwards [(torusFirstStepGridCharacter_memLp Γ τ z).coeFn_toLp,
        (torusFirstStepInteriorVector_memLp D Γ τ x).coeFn_toLp] with q hz hx
      rw [hz, hx, RCLike.inner_apply']
      simp only [torusFirstStepGridCharacter, torusFirstStepInteriorVectorFunction,
        correctGramCharacter, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [torusFirstStepIntegerPoint, momentumPairing, Prod.fst_sub, Prod.snd_sub]
      push_cast
      ring
    _ = _ := by
      rw [torusFirstStepGridMeasure, infraredDiscreteMomentum_integral]
      · simp
      · positivity

/-- Applying the full transformed black stencil to the actual fast
grid covariance gives the interior covariance used by the corrected Gram
theorem. The cancellation holds also at each grid zero. -/
theorem torusFirstTrees_fastGrid_fullStencil_eq_interior
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) (x z : ℤ × ℤ) :
    (∑ r : Fin 3, (fatPatternSymbolWeight D.weights r : ℂ) *
        torusFirstStepFastGridCovariance D Γ τ (fatPatternSymbolNeighbor x r) z) =
      torusFirstStepInteriorGridCovariance D Γ τ x z := by
  let shift : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1)]
  have hdiff (r : Fin 3) :
      fatPatternSymbolNeighbor x r - z = (x - z) + shift r := by
    fin_cases r <;> simp [fatPatternSymbolNeighbor, shift] <;> abel
  have hchar (u v : ℤ × ℤ) (q : ℝ × ℝ) :
      Complex.exp (Complex.I * (momentumPairing q
        (torusFirstStepIntegerPoint u - torusFirstStepIntegerPoint v) : ℂ)) =
        correctGramCharacter (u - v) q := by
    simp [correctGramCharacter, torusFirstStepIntegerPoint, momentumPairing,
      Prod.fst_sub, Prod.snd_sub]
  rw [torusFirstTrees_interiorGridCovariance_eq_average]
  let A := (((Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹ : ℝ) : ℂ)
  let term (r : Fin 3) (η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :=
    let q := torusFirstStepGridPoint Γ τ η
    (fatPatternSymbolWeight D.weights r : ℂ) *
      (firstIntegrationFastMultiplier D q *
        (correctGramCharacter (x - z) q * correctGramCharacter (shift r) q))
  have hrow (r : Fin 3) :
      (fatPatternSymbolWeight D.weights r : ℂ) *
        torusFirstStepFastGridCovariance D Γ τ (fatPatternSymbolNeighbor x r) z =
      A * ∑ η, term r η := by
    unfold torusFirstStepFastGridCovariance term A
    simp_rw [hchar, hdiff, selectedPatchCharacter_add]
    rw [mul_left_comm, Finset.mul_sum]
  simp_rw [hrow]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro η _
  let q := torusFirstStepGridPoint Γ τ η
  have hm := correctFastCovariance_symbol D q (singularTwistTorusMomentum_mem Γ τ η)
  calc
    _ = (∑ r : Fin 3, (fatPatternSymbolWeight D.weights r : ℂ) *
        correctGramCharacter (shift r) q) *
        firstIntegrationFastMultiplier D q * correctGramCharacter (x - z) q := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      unfold term
      dsimp only [q]
      ring
    _ = _ := by
      rw [show (∑ r : Fin 3, (fatPatternSymbolWeight D.weights r : ℂ) *
            correctGramCharacter (shift r) q) = kasteleynSymbol D.weights q from
        selectedPatchCharacter_symbol D.weights q, hm]

end TiltedIsing.Impl.RG
