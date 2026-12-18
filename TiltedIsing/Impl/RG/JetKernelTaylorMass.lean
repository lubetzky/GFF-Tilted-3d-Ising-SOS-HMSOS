-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorRow
public import TiltedIsing.Impl.RG.JetKernelRelativeMass
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-!
# Summing weighted Taylor rows against the input coefficients
 Absolute output masses are bounded in the extended
nonnegative reals before asserting convergence of a complex series.
The estimate retains all source positions and the actual Taylor rows.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Weighted sum-of-rows estimate, valid even for infinite masses.
This applies to the actual complex coefficient series, not to a
separately assigned output envelope. -/
theorem jetWeightedSeriesRow_bound {Z Y : Type*}
    (A : Z → ℂ) (B : Z → Y → ℂ) (v : Z → ENNReal) (w : Y → ENNReal)
    (C : ENNReal) (hrow : ∀ z, ∑' y, w y * ‖B z y‖ₑ ≤ C * v z) :
    (∑' y, w y * ‖∑' z, A z * B z y‖ₑ) ≤
      C * ∑' z, v z * ‖A z‖ₑ := by
  calc
    _ ≤ ∑' y, w y * ∑' z, ‖A z * B z y‖ₑ :=
      ENNReal.tsum_le_tsum (fun y => mul_le_mul_right enorm_tsum_le_tsum_enorm _)
    _ = ∑' z, ‖A z‖ₑ * ∑' y, w y * ‖B z y‖ₑ := by
      simp_rw [enorm_mul, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro z
      apply tsum_congr
      intro y
      ac_rfl
    _ ≤ ∑' z, ‖A z‖ₑ * (C * v z) :=
      ENNReal.tsum_le_tsum (fun z => mul_le_mul_right (hrow z) _)
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      ac_rfl

/-- A finite input weighted mass and finite row constant imply a
finite weighted output mass of the actual coefficient series. -/
theorem jetWeightedSeriesRow_ne_top_of_row_bound {Z Y : Type*}
    (A : Z → ℂ) (B : Z → Y → ℂ) (v : Z → ENNReal) (w : Y → ENNReal)
    (C : ENNReal) (hC : C ≠ ⊤) (hA : (∑' z, v z * ‖A z‖ₑ) ≠ ⊤)
    (hrow : ∀ z, ∑' y, w y * ‖B z y‖ₑ ≤ C * v z) :
    (∑' y, w y * ‖∑' z, A z * B z y‖ₑ) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hA)
    (jetWeightedSeriesRow_bound A B v w C hrow)

end TiltedIsing.Impl.RG
