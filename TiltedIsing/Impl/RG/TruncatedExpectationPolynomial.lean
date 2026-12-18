-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaPairVariables
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic

/-!
# The Gaussian-moment polynomial and its forest expansion

Source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] applies the forest formula to a Gaussian moment. By Wick's
rule this moment is a covariance determinant. The polynomial below assigns a
pair variable to every contraction between different vertices, and one to a
contraction within one vertex. Its coefficients are the actual signed products
of covariance entries in the determinant expansion. Vertices may have unequal
numbers of black and white occurrences; no balance premise is imposed on an
individual vertex.

This is the unconnected moment expansion, before the moment–cumulant relation
selects trees and before the derivatives are collected as marked contractions.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

/-- The real pair-variable monomial of one Wick permutation. The maps `b,w`
record the vertices of the black and white occurrences. -/
@[expose] noncomputable def gaussianMomentMonomial (b w : I → V)
    (σ : Equiv.Perm I) : MvPolynomial (ForestPair V) ℝ :=
  ∏ i, forestPairPolynomial (b (σ i)) (w i)

/-- The actual complex coefficient of this Wick permutation, including its
determinant sign and every covariance factor. -/
@[expose] noncomputable def gaussianMomentCoefficient (C : Matrix I I ℂ)
    (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ) * ∏ i, C (σ i) i

@[simp] theorem eval_one_gaussianMomentMonomial (b w : I → V) (σ : Equiv.Perm I) :
    eval (fun _ => (1 : ℝ)) (gaussianMomentMonomial b w σ) = 1 := by
  simp [gaussianMomentMonomial]

/-- The actual covariance after multiplying cross-vertex entries by their
pair variables and preserving same-vertex entries. -/
@[expose] noncomputable def gaussianMomentMatrix (b w : I → V) (C : Matrix I I ℂ)
    (x : ForestPair V → ℝ) : Matrix I I ℂ :=
  fun i j => (eval x (forestPairPolynomial (b i) (w j)) : ℂ) * C i j

/-- At every interpolation point, the coefficient polynomial is exactly the
determinant of the interpolated covariance, not merely at the all-ones point. -/
theorem gaussianMomentPolynomial_eq_det (b w : I → V) (C : Matrix I I ℂ)
    (x : ForestPair V → ℝ) :
    (∑ σ : Equiv.Perm I, eval x (gaussianMomentMonomial b w σ) •
      gaussianMomentCoefficient C σ) = (gaussianMomentMatrix b w C x).det := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [gaussianMomentMonomial, map_prod, gaussianMomentCoefficient,
    gaussianMomentMatrix, Finset.prod_mul_distrib, Complex.real_smul, Complex.ofReal_prod]
  ring

theorem forestInterpolation_symm (G : SimpleGraph V) (h : Sym2 V → ℝ) (i j : V) :
    forestInterpolation G h i j = forestInterpolation G h j i := by
  unfold forestInterpolation
  apply intervalIntegral.integral_congr
  intro t _
  simp only [forestThresholdMatrix, SimpleGraph.reachable_comm]

/-- Evaluating a pair variable at the forest interpolation recovers the
corresponding matrix entry, including same-vertex contractions. -/
theorem eval_forestPairPolynomial_interpolation (G : SimpleGraph V)
    (h : Sym2 V → ℝ) (i j : V) :
    eval (fun e : ForestPair V => forestInterpolation G h e.1.1 e.1.2)
      (forestPairPolynomial i j) = forestInterpolation G h i j := by
  unfold forestPairPolynomial
  split_ifs with hij
  · subst j
    simp
  · simp only [eval_X]
    unfold forestPairOfNe
    split_ifs
    · rfl
    · exact forestInterpolation_symm G h j i

/-- The Gaussian-moment polynomial specializes to precisely the source's
forest-interpolated covariance, with no change to diagonal blocks. -/
theorem gaussianMomentMatrix_at_forest (b w : I → V) (C : Matrix I I ℂ)
    (G : SimpleGraph V) (h : Sym2 V → ℝ) :
    gaussianMomentMatrix b w C
      (fun e : ForestPair V => forestInterpolation G h e.1.1 e.1.2) =
      fun i j => (forestInterpolation G h (b i) (w j) : ℂ) * C i j := by
  ext i j
  exact congrArg (fun t : ℝ => (t : ℂ) * C i j)
    (eval_forestPairPolynomial_interpolation G h (b i) (w j))

/-- The all-ones value of the Gaussian-moment polynomial is the covariance
determinant, by its actual alternating-permutation expansion. -/
theorem gaussianMomentPolynomial_at_one (b w : I → V) (C : Matrix I I ℂ) :
    (∑ σ : Equiv.Perm I,
      eval (fun _ => (1 : ℝ)) (gaussianMomentMonomial b w σ) •
        gaussianMomentCoefficient C σ) = C.det := by
  simp only [eval_one_gaussianMomentMonomial, one_smul]
  exact (Matrix.det_apply' C).symm

/-- Forest expansion of the actual Wick determinant. This supplies the
polynomial forest-formula step of the connected-expectation proof; it does not
yet assert the connected tree selection or the remaining-minor formula. -/
theorem gaussianMoment_forest_expansion (b w : I → V) (C : Matrix I I ℂ) :
    C.det =
      ∑ S ∈ forestEdgeSets (fun e : ForestPair V => e.1.1) (fun e => e.1.2),
        ∫ h in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          ∑ σ : Equiv.Perm I,
            eval (fun e => forestInterpolation
              (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
              (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S h)
              e.1.1 e.1.2) (forestDerivative S (gaussianMomentMonomial b w σ)) •
                gaussianMomentCoefficient C σ := by
  let e := Fintype.equivFin (ForestPair V)
  let : LinearOrder (ForestPair V) := LinearOrder.lift' e e.injective
  rw [← gaussianMomentPolynomial_at_one b w C]
  exact polynomial_unordered_forest_formula_coefficients _ _
    (fun e => ne_of_lt e.2) forestPair_endpoints_injective
      (gaussianMomentMonomial b w) (gaussianMomentCoefficient C)

end TiltedIsing.Impl.RG
