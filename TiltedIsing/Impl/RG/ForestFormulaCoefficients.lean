-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaCubeExpansion
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Polynomial forest formula with coefficients

The Gaussian moment at source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] has coefficients in an external
Grassmann algebra; the prescribed external coefficient is extracted at the
end. The forest formula commutes with arbitrary finite real-linear
combinations with values in a complete real normed space. Taking that space
to be `ℂ` handles complex external coefficients after extraction.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V E J B : Type*} [Fintype E] [LinearOrder E] [Fintype J]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Vector-valued polynomial forest formula. A polynomial with arbitrary
vector coefficients is a finite sum of real scalar polynomials times fixed
vectors, so no scalar-valued restriction remains on its coefficients. -/
theorem polynomial_unordered_forest_formula_coefficients (a b : E → V)
    (hab : ∀ e, a e ≠ b e) (hinj : Function.Injective (fun e => s(a e, b e)))
    (p : J → MvPolynomial E ℝ) (c : J → B) :
    (∑ j, eval (fun _ => (1 : ℝ)) (p j) • c j) =
      ∑ S ∈ forestEdgeSets a b,
        ∫ h in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          ∑ j, eval (fun e => forestInterpolation (forestEdgeSetGraph a b S)
            (forestEdgeParameters a b S h) (a e) (b e)) (forestDerivative S (p j)) • c j := by
  conv_lhs =>
    arg 2
    ext j
    rw [polynomial_unordered_forest_formula a b hab hinj (p j), Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  have hi (j : J) : IntegrableOn (fun h : S → ℝ =>
      eval (fun e => forestInterpolation (forestEdgeSetGraph a b S)
        (forestEdgeParameters a b S h) (a e) (b e)) (forestDerivative S (p j)) • c j)
      (Set.Icc (fun _ => 0) (fun _ => 1)) :=
    ((continuous_forestDerivative_interpolation a b S
      ((mem_forestEdgeSets a b S).mp hS) (p j)).smul continuous_const).integrableOn_Icc
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_smul_const]

end TiltedIsing.Impl.RG
