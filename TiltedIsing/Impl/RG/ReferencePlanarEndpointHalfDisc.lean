-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointPeriodized
import Mathlib.Tactic

/-! # Half-disc reserves for the planar endpoint estimate -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A positive degree weight can be chosen with the stronger half-unit
geometric reserve needed to make the endpoint constant independent of the
coupling. -/
theorem referencePlanar_degree_parameter_choice_half
    (S ε : ℝ) (B : ℝ≥0∞) (hS : 0 ≤ S) (hε : 0 ≤ ε) (hB : B ≠ ⊤) :
    ∃ ρ : ℝ, 0 < ρ ∧
      4 * (ENNReal.ofReal (2 * ρ * S) * B) * ENNReal.ofReal ε ≤ 1 / 2 := by
  obtain ⟨ρ, hρ, h⟩ := referencePlanar_degree_parameter_choice_ennreal S (2 * ε) B
    hS (by positivity) hB
  refine ⟨ρ, hρ, ?_⟩
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  norm_num only [ENNReal.ofReal_ofNat] at h
  have heq : 4 * (ENNReal.ofReal (2 * ρ * S) * B) *
      (2 * ENNReal.ofReal ε) =
      (4 * (ENNReal.ofReal (2 * ρ * S) * B) * ENNReal.ofReal ε) * 2 := by
    ac_rfl
  rw [heq] at h
  exact le_of_lt ((ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num))
    (Or.inl (by norm_num))).2 (by simpa using h))

/-- Both geometric reserves bounded by one half yield a linear coupling
factor with numerical constant four. -/
theorem referencePlanar_two_geometric_factors_le (t a : ℝ≥0∞)
    (ht : t ≤ 1 / 2) (ha : a ≤ 1 / 2) :
    t * (1 - t)⁻¹ * (1 - a)⁻¹ ≤ 4 * t := by
  have hsub : (1 / 2 : ℝ≥0∞) ≤ 1 - a := by
    have h := tsub_le_tsub_left ha (1 : ℝ≥0∞)
    norm_num at h ⊢
    exact h
  have hinv : (1 - a)⁻¹ ≤ 2 := by
    have h := ENNReal.inv_le_inv.mpr hsub
    norm_num at h ⊢
    exact h
  calc
    t * (1 - t)⁻¹ * (1 - a)⁻¹ ≤ (2 * t) * 2 :=
      mul_le_mul' (referencePlanar_coupling_factor_le t ht) hinv
    _ = (2 * 2) * t := by ac_rfl
    _ = 4 * t := by norm_num

end TiltedIsing.Impl.RG
