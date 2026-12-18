-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import Mathlib.Tactic

/-! # The degree reserve for the changed shell and marked suffix -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- A single forcing width pays two field conversions and the unary
reserve of the marked suffix. Each conversion spends the factor 24/25. -/
theorem nativePositionPlane_shortLagTrimReserve
    (κ ρ Γ G : ℝ) (hρ : 0 < ρ) (hG : 0 ≤ G) (hΓ : 6*G ≤ Γ)
    (hTrim : ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25) :
    ENNReal.ofReal
      (512*G/(((24/25 : ℝ)^3*ρ)^2) * nativePositionPlaneTrimConstant κ) ≤ 1/100 := by
  let T := nativePositionPlaneTrimConstant κ
  have hT : 0 ≤ T := nativePositionPlaneTrimConstant_nonneg κ
  have hE : (1/25 : ℝ≥0∞) = ENNReal.ofReal (1/25 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hE, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hTrim
  have hReal : 512*G/(((24/25 : ℝ)^3*ρ)^2) * T ≤ 1/100 := by
    rw [show (((24/25 : ℝ)^3*ρ)^2) = (24/25)^6*ρ^2 by ring]
    have hCoe : 512*G/ρ^2*T ≤ (512*Γ/ρ^2*T)/6 := by
      have h := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ (by norm_num : 0 ≤ (512 : ℝ)))
          (sq_nonneg ρ)) hT
      linarith only [show 512*(6*G)/ρ^2*T = 6*(512*G/ρ^2*T) by ring, h]
    rw [mul_comm ((24/25 : ℝ)^6), ← div_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by norm_num : 0 < (24/25 : ℝ)^6)).mpr
    norm_num at *
    linarith only [hTrim, hCoe]
  refine (ENNReal.ofReal_le_ofReal hReal).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

end TiltedIsing.Impl.Reference.Packet7R1
