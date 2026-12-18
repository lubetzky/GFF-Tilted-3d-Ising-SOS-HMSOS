-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! # Finite regrouping of signed contracted sums -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Reindex the picks and their dependent matching fibres at each local field permutation.
The rows carry their own Wick and exterior signs, so the required row comparison is the
signed comparison on the transported matching. The product of the inverse local field
factorials cancels the number of local permutations. A matching fibre may include
line flavours and exterior orderings and may be empty. -/
theorem routeB_contractedSum_regroup
    (v : Type*) [Fintype v] [DecidableEq v] (fields : v → ℕ)
    (leftPick : (∀ i, Equiv.Perm (Fin (fields i))) → Type*)
    (rightPick : Type*)
    (leftMatch : ∀ π, leftPick π → Type*) (rightMatch : rightPick → Type*)
    [∀ π, Fintype (leftPick π)] [Fintype rightPick]
    [∀ π p, Fintype (leftMatch π p)] [∀ p, Fintype (rightMatch p)]
    (pick : ∀ π, leftPick π ≃ rightPick)
    (matching : ∀ π p, leftMatch π p ≃ rightMatch (pick π p))
    (left : ∀ π p, leftMatch π p → ℂ) (right : ∀ p, rightMatch p → ℂ)
    (hrow : ∀ π p σ, left π p σ = right (pick π p) (matching π p σ)) :
    (∑ π, (∏ i, ((fields i).factorial : ℂ)⁻¹) * ∑ p, ∑ σ, left π p σ) =
      ∑ p, ∑ σ, right p σ := by
  classical
  have hp (π : ∀ i, Equiv.Perm (Fin (fields i))) :
      (∑ p, ∑ σ, left π p σ) = ∑ p, ∑ σ, right p σ := by
    apply Fintype.sum_equiv (pick π)
    intro p
    exact Fintype.sum_equiv (matching π p) _ _ (hrow π p)
  simp_rw [hp]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_fin, Nat.cast_prod, Finset.prod_inv_distrib]
  rw [← mul_assoc, mul_inv_cancel₀, one_mul]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- Move the fast-pair reversal sign from the plane read to the Wick sign.
All coefficients and both loop values are explicit. -/
theorem routeB_signedContraction_eq
    (pairs : ℕ) (planeSign matchingSign latticeSign coefficient planeLoop latticeLoop plane : ℂ)
    (hSign : latticeSign * (-1) ^ pairs = planeSign * matchingSign)
    (hPlane : plane = matchingSign * (coefficient * (-1) ^ pairs) * planeLoop)
    (hLoop : planeLoop = latticeLoop) :
    planeSign * plane = latticeSign * coefficient * latticeLoop := by
  rw [hPlane, hLoop]
  rw [← mul_assoc planeSign (matchingSign * _) latticeLoop, ← mul_assoc planeSign matchingSign, hSign.symm]
  have h : (-1 : ℂ) ^ pairs * (-1) ^ pairs = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (latticeSign * coefficient) * ((-1) ^ pairs * (-1) ^ pairs) * latticeLoop := by
      ac_rfl
    _ = _ := by rw [h, mul_one]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
