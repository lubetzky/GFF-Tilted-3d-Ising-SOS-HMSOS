-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedActivityScaling
public import TiltedIsing.Impl.RG.BulkFirstStepMarkedRootCumulant
import Mathlib.Tactic

/-! # The spatial norm retaining source endpoints and scalar terms

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Unlike the norm rooted only at a remaining field,
this norm includes a scalar whenever a marked source contains the root.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Finite-output version of the summand in eq. (5.10) [`eq:source-marked-norm`]. -/
noncomputable def firstBulkMarkedPolynomialNorm {d : ℕ} (X : Algebra d)
    (output : Fin (2*d) → FieldOccurrence) (marks : Finset FieldOccurrence)
    (a : ℝ) (root : FieldOccurrence) : ℝ≥0∞ :=
  ∑ U : Finset (Fin (2*d)), if root ∈ marks ∪ U.image output then
    ENNReal.ofReal (‖(monomialBasis d).coord U X‖ *
      Real.exp (a*anchoredTreeLength (marks ∪ U.image output))) else 0

/-- Scalar multiplication factors out of the full source-rooted norm. -/
theorem firstBulkMarkedPolynomialNorm_smul {d : ℕ} (X : Algebra d) (z : ℂ)
    (output : Fin (2*d) → FieldOccurrence) (marks : Finset FieldOccurrence)
    (a : ℝ) (root : FieldOccurrence) :
    firstBulkMarkedPolynomialNorm (z • X) output marks a root =
      ENNReal.ofReal ‖z‖ * firstBulkMarkedPolynomialNorm X output marks a root := by
  unfold firstBulkMarkedPolynomialNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  split_ifs
  · rw [map_smul,norm_smul,mul_assoc,ENNReal.ofReal_mul (norm_nonneg _)]
  · simp

/-- The original logarithmic symmetry factor is preserved even for a
source-rooted scalar coefficient. -/
theorem firstBulkMarkedPolynomialNorm_factorial {d : ℕ} (X : Algebra d)
    (output : Fin (2*d) → FieldOccurrence) (marks : Finset FieldOccurrence)
    (a : ℝ) (root : FieldOccurrence) (r : ℕ) :
    firstBulkMarkedPolynomialNorm ((((r+1).factorial : ℂ))⁻¹ • X) output marks a root =
      firstBulkMarkedPolynomialNorm X output marks a root / ((r+1).factorial : ℝ≥0∞) := by
  rw [firstBulkMarkedPolynomialNorm_smul,norm_inv,Complex.norm_natCast]
  rw [ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_natCast]
  exact mul_comm _ _

/-- The positive Taylor norm can be bounded before summing any complex
coefficients. Marks may vary with the multi-index. -/
theorem firstBulkMarkedPolynomialNorm_taylor_bound {d : ℕ} {I : Type*}
    (X : Algebra d) (output : Fin (2*d) → FieldOccurrence)
    (marks : I → Finset FieldOccurrence) (a : ℝ) (root : FieldOccurrence)
    (coefficient weight : I → ℝ) (hcoefficient : ∀ i, 0 ≤ coefficient i)
    (hweight : ∀ i, 0 ≤ weight i) (K : ℝ≥0∞)
    (hK : ∀ i, coefficient i ≠ 0 → firstBulkMarkedPolynomialNorm X output (marks i) a root ≤ K) :
    (∑' i, ENNReal.ofReal (weight i) *
      firstBulkMarkedPolynomialNorm ((coefficient i : ℂ) • X) output (marks i) a root) ≤
      (∑' i, ENNReal.ofReal (coefficient i*weight i))*K := by
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [firstBulkMarkedPolynomialNorm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hcoefficient i),mul_comm (coefficient i),ENNReal.ofReal_mul (hweight i),mul_assoc]
  by_cases hi : coefficient i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hK i hi) bot_le) bot_le

end TiltedIsing.Impl.RG
