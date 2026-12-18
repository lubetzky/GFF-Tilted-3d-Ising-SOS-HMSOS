-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingDiagShapeAux
import Mathlib.Tactic

/-! # The family spatial-rate bound is below the slice spatial-rate bound -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.RG

/-- The right-hand side of the ultraviolet spatial-rate hypothesis, written with the family constants,
is below the same expression with the slice constants. -/
theorem uvRateBound_family_le_slice {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {β : ℝ} (hβ : β ∈ (F.slice β).betaRange) (hHpos : 0 < F.shapeConstant)
    (cB a η sMax : ℝ) (hcB : 0 ≤ cB) (ha : 0 ≤ a) (hη : 0 ≤ η) :
    min (min cB a / Real.sqrt (6 * F.shapeConstant * sMax))
        ((2 * η * min F.cstar (18 * F.shapeConstant)⁻¹) / Real.sqrt sMax) ≤
      min (min cB a / Real.sqrt (6 * (F.slice β).shapeConstant * sMax))
        ((2 * η * min (F.slice β).cstar (18 * (F.slice β).shapeConstant)⁻¹) / Real.sqrt sMax) := by
  have hbound := F.shapeConstant_bound β hβ
  have hpos := (F.slice β).shapeConstant_pos
  refine min_le_min ?_ ?_
  · have hx : 0 ≤ min cB a := le_min hcB ha
    rcases lt_trichotomy sMax 0 with hs | hs | hs
    · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith), Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
    · subst hs; simp
    · exact div_le_div_of_nonneg_left hx (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith))
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (minThreshold_family_le_slice F hβ) (by positivity)) (Real.sqrt_nonneg _)

/-- The slice decay `exp(-a sqrt(N/(6 shape)))` is below the family decay. -/
theorem sqrtDecay_slice_le_family {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {β : ℝ} (hβ : β ∈ (F.slice β).betaRange) (a N : ℝ) (ha : 0 ≤ a) (hN : 0 ≤ N) :
    Real.exp (-a * Real.sqrt (N / (6 * (F.slice β).shapeConstant))) ≤
      Real.exp (-a * Real.sqrt (N / (6 * F.shapeConstant))) := by
  have hbound := F.shapeConstant_bound β hβ
  have hpos := (F.slice β).shapeConstant_pos
  refine Real.exp_le_exp.mpr ?_
  have hsq : Real.sqrt (N / (6 * F.shapeConstant)) ≤ Real.sqrt (N / (6 * (F.slice β).shapeConstant)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hN (by positivity) (by nlinarith))
  nlinarith [mul_le_mul_of_nonneg_left hsq ha]

/-- The slice threshold decay is below the family threshold decay. -/
theorem thresholdDecay_slice_le_family {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {β : ℝ} (hβ : β ∈ (F.slice β).betaRange) (η N : ℝ) (hη : 0 ≤ η) (hN : 0 ≤ N) :
    Real.exp (-(2 * η * min (F.slice β).cstar (18 * (F.slice β).shapeConstant)⁻¹ * N)) ≤
      Real.exp (-(2 * η * min F.cstar (18 * F.shapeConstant)⁻¹ * N)) := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (minThreshold_family_le_slice F hβ) (by positivity)) hN

end TiltedIsing.Impl.RG.Weak51
