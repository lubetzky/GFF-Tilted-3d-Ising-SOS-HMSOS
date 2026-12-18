-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationHistories
import Mathlib.Tactic

/-!
# Compatibility of marked contractions with the Gaussian forest formula

Source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: the complex covariance determinant and the real
pair-variable polynomials with complex Wick coefficients are two expressions
for the same polynomial. Their mixed derivatives agree at every real
interpolation point.
-/

public section

open Classical MvPolynomial
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V : Type*} [LinearOrder V]

theorem wickMatrixPolynomial_eq_map {q : ℕ} (b w : Fin q → V)
    (C₀ : Matrix (Fin q) (Fin q) ℂ) (i j : Fin q) :
    wickMatrixPolynomial b w C₀ i j =
      map (algebraMap ℝ ℂ) (forestPairPolynomial (b i) (w j)) * C (C₀ i j) := by
  unfold wickMatrixPolynomial forestPairPolynomial
  split_ifs <;> simp

/-- Both covariance-polynomial representations have exactly the same
determinant coefficients, including the Wick permutation signs. -/
theorem wickMatrixPolynomial_det_eq {q : ℕ} (b w : Fin q → V)
    (C₀ : Matrix (Fin q) (Fin q) ℂ) :
    (wickMatrixPolynomial b w C₀).det =
      ∑ σ : Equiv.Perm (Fin q), C (gaussianMomentCoefficient C₀ σ) *
        map (algebraMap ℝ ℂ) (gaussianMomentMonomial b w σ) := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [wickMatrixPolynomial_eq_map, Finset.prod_mul_distrib,
    gaussianMomentCoefficient, gaussianMomentMonomial, map_prod, map_mul]
  simp only [map_intCast]
  ring

theorem wickHistoryDerivative_map {E : Type*} (es : List E)
    (p : MvPolynomial E ℝ) :
    wickHistoryDerivative es (map (algebraMap ℝ ℂ) p) =
      map (algebraMap ℝ ℂ) (wickHistoryDerivative es p) := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih => simp only [wickHistoryDerivative_cons, pderiv_map, ih]

theorem eval_complex_map_real {E : Type*} (x : E → ℝ) (p : MvPolynomial E ℝ) :
    eval (fun e => (x e : ℂ)) (map (algebraMap ℝ ℂ) p) = (eval x p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p e hp => simp [hp]

/-- The integrand in the Gaussian forest formula is precisely the
evaluated mixed derivative of the actual complex determinant. -/
theorem gaussianMoment_derivative_eq_wickDerivative {q : ℕ}
    (es : List (ForestPair V)) (b w : Fin q → V)
    (C₀ : Matrix (Fin q) (Fin q) ℂ) (x : ForestPair V → ℝ) :
    (∑ σ : Equiv.Perm (Fin q),
      eval x (wickHistoryDerivative es (gaussianMomentMonomial b w σ)) •
        gaussianMomentCoefficient C₀ σ) =
      eval (fun e => (x e : ℂ))
        (wickHistoryDerivative es (wickMatrixPolynomial b w C₀).det) := by
  rw [wickMatrixPolynomial_det_eq, wickHistoryDerivative_sum]
  simp only [wickHistoryDerivative_C_mul, wickHistoryDerivative_map,
    map_sum, map_mul, eval_C, eval_complex_map_real, Complex.real_smul]
  apply Finset.sum_congr rfl
  intro σ _
  exact mul_comm _ _

/-- The marked-contraction sum and the Gaussian forest-formula integrand
agree at every interpolation point. The minor in each summand has exactly
`q - es.length` rows and columns. -/
theorem gaussianMoment_derivative_eq_marked_sum {q : ℕ}
    (es : List (ForestPair V)) (b w : Fin q → V)
    (C₀ : Matrix (Fin q) (Fin q) ℂ) (x : ForestPair V → ℝ) :
    (∑ σ : Equiv.Perm (Fin q),
      eval x (wickHistoryDerivative es (gaussianMomentMonomial b w σ)) •
        gaussianMomentCoefficient C₀ σ) =
      ∑ h : ContractionHistory q es.length,
        contractionHistoryWeight es b w C₀ h *
          eval (fun e => (x e : ℂ)) (contractionHistoryMinor es b w C₀ h) := by
  rw [gaussianMoment_derivative_eq_wickDerivative,
    wickHistoryDerivative_eq_history_sum]
  simp only [map_sum, map_mul, eval_C]

end TiltedIsing.Impl.RG
