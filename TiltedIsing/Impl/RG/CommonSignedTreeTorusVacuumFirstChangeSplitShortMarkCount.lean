-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortHistoryMass
import Mathlib.Tactic

/-! # Spending an endpoint reserve for the first-change marks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The number of possible changed selected lines and residual
entries consumes a single exponential reserve in the total endpoint
pair count. The bound includes the unary order. -/
theorem vacuumShortMarkCount_le_exp (q k : ℕ) (hk : k ≤ q)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    (k : ℝ) + ((q-k : ℕ) : ℝ)^2 * M ≤
      (a⁻¹ + 2*M/(a^2)) * Real.exp (a*q) := by
  let t := a*(q : ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have h₁ := Real.pow_div_factorial_le_exp t ht 1
  have h₂ := Real.pow_div_factorial_le_exp t ht 2
  norm_num only [pow_one, Nat.factorial_succ, Nat.factorial_zero, Nat.reduceMul,
    Nat.cast_one, Nat.cast_ofNat, div_one] at h₁ h₂
  have hq : (q : ℝ) ≤ a⁻¹ * Real.exp t := by
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ ha]
    simpa only [t, mul_comm] using h₁
  have hsq : (q : ℝ)^2 ≤ (2/(a^2)) * Real.exp t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha 2)]
    have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h₂
    simpa only [t, mul_pow, mul_comm] using h
  have hl : ((q-k : ℕ) : ℝ)^2 ≤ (q : ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le _ _)) 2
  calc
    _ ≤ a⁻¹ * Real.exp t + ((2/(a^2)) * Real.exp t) * M :=
      add_le_add ((Nat.cast_le.mpr hk).trans hq)
        (mul_le_mul_of_nonneg_right (hl.trans hsq) hM)
    _ = _ := by unfold t; ring

end TiltedIsing.Impl.RG.Packet3

