-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Exact Taylor differences along a Fourier displacement

The first and second remainders of a Fourier character are integral
averages of the same character at translated positions, multiplied by one
and two momentum factors. The identities are used to distribute derivatives
onto the retained field legs, the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
-/

@[expose] public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

/-- First Fourier difference with one explicit momentum factor. -/
theorem exp_sub_one_eq_mul_integral (z : ℂ) :
    Complex.exp z - 1 =
      z * (∫ t : ℝ in 0..1, Complex.exp (z * (t : ℂ))) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [integral_exp_mul_complex hz]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
    field_simp

/-- Affine Fourier difference with two explicit momentum factors. -/
theorem exp_sub_affine_eq_mul_integral (z : ℂ) :
    Complex.exp z - 1 - z =
      z ^ 2 * (∫ t : ℝ in 0..1, (1 - (t : ℂ)) * Complex.exp (z * (t : ℂ))) := by
  let u (t : ℝ) : ℂ := 1 - (t : ℂ)
  let v (t : ℝ) : ℂ := Complex.exp (z * (t : ℂ))
  have hu (t : ℝ) : HasDerivAt u (-1) t := by
    have h := ((hasDerivAt_id (x := (t : ℂ))).comp_ofReal)
    simpa [u] using h.const_sub (1 : ℂ)
  have hv (t : ℝ) : HasDerivAt v (z * v t) t := by
    have ht := ((hasDerivAt_id (x := (t : ℂ))).const_mul z).comp_ofReal
    simpa [v, mul_comm, Function.comp_def] using (Complex.hasDerivAt_exp _).comp t ht
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := u) (v := v) (u' := fun _ => (-1 : ℂ)) (v' := fun t => z * v t)
    (by dsimp [u]; fun_prop) (by dsimp [v]; fun_prop)
    (fun t _ => hu t) (fun t _ => hv t)
    (continuous_const.intervalIntegrable _ _) (by apply Continuous.intervalIntegrable; dsimp [v]; fun_prop)
  have hleft : (∫ t : ℝ in 0..1, u t * (z * v t)) = z * (∫ t : ℝ in 0..1, u t * v t) := by
    simp only [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  rw [hleft, intervalIntegral.integral_const_mul] at hparts
  simp only [u, v, Complex.ofReal_one, Complex.ofReal_zero, sub_self, sub_zero, mul_one, mul_zero,
    Complex.exp_zero, zero_mul, one_mul, neg_mul, zero_sub] at hparts
  have hfirst := exp_sub_one_eq_mul_integral z
  calc
    _ = z * ((∫ t : ℝ in 0..1, Complex.exp (z * (t : ℂ))) - 1) := by rw [hfirst]; ring
    _ = z ^ 2 * (∫ t : ℝ in 0..1, (1 - (t : ℂ)) * Complex.exp (z * (t : ℂ))) := by
      rw [show (∫ t : ℝ in 0..1, Complex.exp (z * (t : ℂ))) - 1 =
        z * (∫ t : ℝ in 0..1, (1 - (t : ℂ)) * Complex.exp (z * (t : ℂ))) by
          linear_combination hparts.symm]
      ring

/-- Anchoring the three other legs of an ordered quartic at its root leaves
three signed terms, each with one field difference. The Grassmann order
is preserved in every term. -/
theorem orderedQuartic_sub_anchored {A : Type*} [Ring A]
    (root a₁ a₂ a₃ b₁ b₂ b₃ : A) :
    root * a₁ * a₂ * a₃ - root * b₁ * b₂ * b₃ =
      root * (a₁ - b₁) * a₂ * a₃ +
        root * b₁ * (a₂ - b₂) * a₃ +
        root * b₁ * b₂ * (a₃ - b₃) := by
  noncomm_ring

end TiltedIsing.Impl.Reference
