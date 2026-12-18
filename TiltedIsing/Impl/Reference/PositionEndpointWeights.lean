-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import Mathlib.Tactic

/-! # Compatible degree reserve for the three-quarter endpoint rate -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- At a fixed positive spatial weight, the endpoint reserve implies the
ordinary prefix reserve. Both are met by increasing the degree weight
after fixing the spatial weight. -/
theorem nativePosition_endpointWeight_choice (Γ κ : ℝ) :
    ∃ ρ > 0, 20 * Real.sqrt Γ ≤ ρ ∧
      ENNReal.ofReal (512 * Γ / ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 ∧
      512 * Γ / ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 := by
  let x := 512 * Γ * nativePositionPlaneTrimConstant κ
  let ρ := max 1 (max (20 * Real.sqrt Γ) (Real.sqrt (25 * max 0 x)))
  have hρ : 0 < ρ := zero_lt_one.trans_le (le_max_left _ _)
  have hρΓ : 20 * Real.sqrt Γ ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have hxρ : Real.sqrt (25 * max 0 x) ≤ ρ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hsq : 25 * max 0 x ≤ ρ^2 := by
    rw [← Real.sq_sqrt (show 0 ≤ 25 * max 0 x by positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hxρ _
  have hx : x / ρ^2 ≤ 1/25 := by
    apply (div_le_iff₀ (sq_pos_of_pos hρ)).2
    linarith only [hsq, le_max_right 0 x]
  have hb : 512 * Γ / ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/25 := by
    rw [div_mul_eq_mul_div]
    exact hx
  refine ⟨ρ, hρ, hρΓ, ?_, hb.trans (by norm_num)⟩
  simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal hb

/-- The endpoint reserve can be used directly in the real-valued
ordinary plane induction. -/
theorem nativePosition_planeTrimReserve_of_endpointReserve {x : ℝ}
    (h : ENNReal.ofReal x ≤ 1/25) : x ≤ 1/4 := by
  have he : ENNReal.ofReal x ≤ ENNReal.ofReal (1/25 : ℝ) := by
    simpa [ENNReal.ofReal_div_of_pos] using h
  exact ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 he).trans (by norm_num)

end TiltedIsing.Impl.Reference.Packet7R1
