-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
import Mathlib.Tactic

/-! # Monotonicity of the shape thresholds along the diagonal slices -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.RG

/-- The family threshold `(18 F.shapeConstant)⁻¹` is below the slice threshold. -/
theorem inv18_family_le_slice {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {β : ℝ} (hβ : β ∈ (F.slice β).betaRange) :
    (18 * F.shapeConstant)⁻¹ ≤ (18 * (F.slice β).shapeConstant)⁻¹ :=
  inv_anti₀ (mul_pos (by norm_num) (F.slice β).shapeConstant_pos)
    (mul_le_mul_of_nonneg_left (F.shapeConstant_bound β hβ) (by norm_num))

/-- The family threshold `min F.cstar (18 F.shapeConstant)⁻¹` is below the slice threshold. -/
theorem minThreshold_family_le_slice {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {β : ℝ} (hβ : β ∈ (F.slice β).betaRange) :
    min F.cstar (18 * F.shapeConstant)⁻¹ ≤
      min (F.slice β).cstar (18 * (F.slice β).shapeConstant)⁻¹ :=
  min_le_min (F.cstar_bound β hβ) (inv18_family_le_slice F hβ)

end TiltedIsing.Impl.RG.Weak51
