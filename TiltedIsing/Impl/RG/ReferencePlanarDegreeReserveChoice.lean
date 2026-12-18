-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCanonicalArbitraryWeight
public import TiltedIsing.Impl.RG.ReferencePlanarParameterChoice
import Mathlib.Tactic

/-! # Selecting the planar degree reserve at a prescribed weight -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Every finite prescribed degree weight admits an ultraviolet parameter
satisfying both the smallness requirement and the geometric reserve. -/
theorem referencePlanar_degreeReserve_exists (a : ℝ≥0∞) (ha : a ≠ ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ Real.sqrt 1000 * ε ≤ 1 / 64 ∧
      4 * a * ENNReal.ofReal ε < 1 := by
  obtain ⟨r, hr, hratio⟩ := referencePlanar_degree_parameter_choice
    1 1 a.toReal (by norm_num) (by norm_num) ENNReal.toReal_nonneg
  let ε : ℝ := min r (1 / (128 * (1 + Real.sqrt 1000)))
  have hsq : 0 ≤ Real.sqrt 1000 := Real.sqrt_nonneg _
  have hd : 0 < 128 * (1 + Real.sqrt 1000) := by positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεr : ε ≤ r := min_le_left _ _
  have hεs : ε ≤ 1 / (128 * (1 + Real.sqrt 1000)) := min_le_right _ _
  have hm : ε * (128 * (1 + Real.sqrt 1000)) ≤ 1 :=
    (le_div_iff₀ hd).mp hεs
  have hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by nlinarith
  have hreal : 4 * a.toReal * ε < 1 := by nlinarith [mul_nonneg (show 0 ≤ a.toReal from ENNReal.toReal_nonneg) (sub_nonneg.mpr hεr)]
  have h : ENNReal.ofReal (4 * a.toReal * ε) < 1 := ENNReal.ofReal_lt_one.mpr hreal
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * a.toReal),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (4 : ℝ)), ENNReal.ofReal_toReal ha] at h
  exact ⟨ε, hε, hsmall, by simpa using h⟩

end TiltedIsing.Impl.RG
