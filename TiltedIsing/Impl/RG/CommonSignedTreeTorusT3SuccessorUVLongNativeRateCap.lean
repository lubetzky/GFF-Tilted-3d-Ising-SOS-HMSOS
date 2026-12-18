-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedFastLineCircle
import Mathlib.Tactic

/-! # The selector rate at the half-scale fast line mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

/-- The selector cap `2^(1/4) * a ≤ κ_res` puts the consumer exponent
`a * sqrt (s/2)` below the exponent admitted by the uniform fast-line estimate
at source scale `s`. -/
theorem uvLongNativeFastLineRate_le_of_selectorCap
    {a κres s sc : ℝ} (hsc : sc = s / 2)
    (hcap : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κres) :
    a * Real.sqrt sc ≤
      (κres / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s / 2) := by
  have hfactor : Real.rpow 2 (1 / 4 : ℝ) = Real.sqrt (Real.sqrt 2) := by
    calc
      Real.rpow 2 (1 / 4 : ℝ) = Real.rpow 2 ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by
        congr 1
        norm_num
      _ = Real.rpow (Real.rpow 2 (1 / 2 : ℝ)) (1 / 2 : ℝ) :=
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _
      _ = Real.sqrt (Real.sqrt 2) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        rfl
  have hcoef : 0 < Real.sqrt (Real.sqrt 2) := by positivity
  have ha : a ≤ κres / Real.sqrt (Real.sqrt 2) := by
    apply (le_div_iff₀ hcoef).2
    rw [hfactor] at hcap
    simpa [mul_comm] using hcap
  rw [hsc]
  exact mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
