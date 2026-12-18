-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceSymmetry
import Mathlib.Analysis.Complex.Exponential

/-! # A finite-cutoff bound for the constant-source determinant -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Inversion pairs the linear determinant factors into quadratic factors. -/
theorem referenceLatticeConstantSourceFactor_sq
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ) :
    referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω z ^ 2 =
      ∏ k : ReferenceLatticeRetainedMode χ B hB N,
        (1 - (z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2) := by
  rw [pow_two]
  conv_lhs => arg 2; rw [← referenceLatticeConstantSourceFactor_even χ B hB N ω z]
  unfold referenceLatticeConstantSourceFactor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  change (1 - z * referenceLatticePropagatorMultiplier χ B hB N ω k) *
    (1 - (-z) * referenceLatticePropagatorMultiplier χ B hB N ω k) = _
  ring

/-- At each cutoff the paired determinant obeys a quadratic exponential bound.
The sum in this estimate still depends on the cutoff; uniform control requires
cancellation in the quadratic trace. -/
theorem referenceLatticeConstantSourceFactor_norm_sq_le_exp
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ) :
    ‖referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω z‖ ^ 2 ≤
      Real.exp (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        ‖z * referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 2) := by
  rw [← norm_pow, referenceLatticeConstantSourceFactor_sq, norm_prod]
  calc
    _ ≤ ∏ k : ReferenceLatticeRetainedMode χ B hB N,
        (1 + ‖z * referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 2) := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro k hk
          calc
            _ ≤ ‖(1 : ℂ)‖ + ‖(z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2‖ := norm_sub_le _ _
            _ = _ := by simp [norm_pow]
    _ ≤ _ := Real.prod_one_add_le_exp_sum _ (fun _ => sq_nonneg _)

end TiltedIsing.Impl.RG
