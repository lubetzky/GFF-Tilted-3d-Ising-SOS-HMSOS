-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationConnected
public import TiltedIsing.Impl.Grassmann.Berezin
import Mathlib.Tactic

/-!
# Even complete vertices and prescribed external coefficients

Source Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Evenness refers to the complete vertex,
including its external generators. Such a monomial is central in the actual
exterior algebra, regardless of how many integrated generators it contains.
The second result extracts an actual exterior-algebra monomial coefficient
after applying the connected polynomial operation.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Even complete Grassmann monomials commute with every complete monomial.
No parity condition on an integrated submonomial is required. -/
theorem completeEvenVertex_commute_monomial {M : Type*} [AddCommGroup M] [Module ℂ M]
    {m r : ℕ} (v : Fin m → M) (hm : Even m) (w : Fin r → M) :
    Commute (ExteriorAlgebra.ιMulti ℂ m v) (ExteriorAlgebra.ιMulti ℂ r w) := by
  change _ * _ = _ * _
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm]
  have hs : (-1 : ℤˣ) ^ (r * m) = 1 := by
    apply Units.ext
    change (-1 : ℤ) ^ (r * m) = 1
    exact (hm.mul_left r).neg_one_pow
  rw [hs, one_smul]

/-- A complete even vertex is central in the full exterior algebra. Thus
grouping complete vertices by partition blocks introduces no permutation
sign, including when their integrated submonomials are odd or unbalanced. -/
theorem completeEvenVertex_commute {M : Type*} [AddCommGroup M] [Module ℂ M]
    {m : ℕ} (v : Fin m → M) (hm : Even m) (F : ExteriorAlgebra ℂ M) : Commute (ExteriorAlgebra.ιMulti ℂ m v) F := by
  induction F using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commute_algebraMap_right r _
  | ι w =>
    simpa only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
      mul_one] using completeEvenVertex_commute_monomial v hm (fun _ : Fin 1 => w)
  | mul a b ha hb => exact ha.mul_right hb
  | add a b ha hb => exact ha.add_right hb

variable {V J : Type*} [Fintype V] [LinearOrder V] [Fintype J]

/-- A prescribed external monomial coefficient is extracted from actual
exterior-algebra coefficients after the connected polynomial operation. The
coefficient map is the exterior-algebra basis coordinate, not a new
scalar parameter or a hypothesis about the resulting forest expansion.
This linear compatibility does not itself prove Gaussian block factorization. -/
theorem connectedForestFormula_externalCoefficient {d : ℕ}
    (p : J → MvPolynomial (ForestPair V) ℝ) (a : J → Grassmann.Algebra d)
    (externalMonomial : Finset (Fin (2 * d))) :
    (Grassmann.monomialBasis d).coord externalMonomial
      (∑ j, eval (fun _ => (1 : ℝ)) (wickConnectedPolynomial (p j)) • a j) =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          ∑ j, eval (fun e : ForestPair V => forestInterpolation
            (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
            (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S s)
            e.1.1 e.1.2) (forestDerivative S (p j)) •
              (Grassmann.monomialBasis d).coord externalMonomial (a j) := by
  let ℓ := ((Grassmann.monomialBasis d).coord externalMonomial).restrictScalars ℝ
  change ℓ (∑ j, _ • a j) = _
  rw [map_sum]
  calc
    _ = ∑ j, eval (fun _ => (1 : ℝ)) (wickConnectedPolynomial (p j)) • ℓ (a j) :=
      Finset.sum_congr rfl (fun j _ => ℓ.map_smul _ _)
    _ = _ := polynomial_connected_forest_formula_coefficients p (fun j => ℓ (a j))

end TiltedIsing.Impl.RG
