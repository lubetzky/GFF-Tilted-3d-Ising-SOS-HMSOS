-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaCoefficients
import Mathlib.Order.Basic
import Mathlib.Tactic

/-!
# Canonical unordered pair variables

The pair variables in the Taylor forest formula (source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]) are
indexed by distinct vertices. This module supplies that carrier and states the
polynomial formula without endpoint-injectivity or no-loop premises: both
properties are proved for the actual pair carrier.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable (V : Type*) [LinearOrder V]

/-- Unordered distinct vertex pairs, represented in increasing order. -/
abbrev ForestPair := {e : V × V // e.1 < e.2}

variable {V}

theorem forestPair_endpoints_injective :
    Function.Injective (fun e : ForestPair V => s(e.1.1, e.1.2)) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (lt_asymm hab hcd)

/-- The canonical pair label of two unequal vertices. -/
@[expose] noncomputable def forestPairOfNe (i j : V) (hij : i ≠ j) : ForestPair V :=
  if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h) hij.symm⟩

theorem forestPairOfNe_endpoints (i j : V) (hij : i ≠ j) :
    s((forestPairOfNe i j hij).1.1, (forestPairOfNe i j hij).1.2) = s(i, j) := by
  unfold forestPairOfNe
  split_ifs <;> simp only [Sym2.eq_swap]

/-- Covariances at the same vertex have interpolation one; different vertices
carry the variable of their unordered pair. -/
@[expose] noncomputable def forestPairPolynomial (i j : V) : MvPolynomial (ForestPair V) ℝ :=
  if h : i = j then 1 else X (forestPairOfNe i j h)

@[simp] theorem eval_one_forestPairPolynomial (i j : V) :
    eval (fun _ => (1 : ℝ)) (forestPairPolynomial i j) = 1 := by
  unfold forestPairPolynomial
  split_ifs <;> simp

variable [Fintype V]

/-- The polynomial Brydges–Kennedy formula on the actual pair-variable
carrier. No forest-formula input or endpoint premise is assumed. -/
theorem polynomial_brydgesKennedy_forest_formula (p : MvPolynomial (ForestPair V) ℝ) :
    eval (fun _ => (1 : ℝ)) p =
      ∑ S ∈ forestEdgeSets (fun e : ForestPair V => e.1.1) (fun e => e.1.2),
        ∫ h in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          eval (fun e => forestInterpolation
            (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
            (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S h)
            e.1.1 e.1.2) (forestDerivative S p) := by
  let e := Fintype.equivFin (ForestPair V)
  let : LinearOrder (ForestPair V) := LinearOrder.lift' e e.injective
  exact polynomial_unordered_forest_formula _ _ (fun e => ne_of_lt e.2)
    forestPair_endpoints_injective p

end TiltedIsing.Impl.RG
