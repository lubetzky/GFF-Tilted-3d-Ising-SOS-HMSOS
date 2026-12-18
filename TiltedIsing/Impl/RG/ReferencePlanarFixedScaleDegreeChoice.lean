-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarParameterChoice
import Mathlib.Tactic

/-! # Fixed-scale degree reserve

A positive output degree weight can be chosen after fixing the initial scale
and before choosing the coupling. -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A finite sampling cost can be absorbed into any positive degree reserve. -/
theorem referencePlanar_degree_parameter_choice_reserve
    (S ρ : ℝ) (B : ℝ≥0∞) (hS : 0 ≤ S) (hρ : 0 < ρ) (hB : B ≠ ⊤) :
    ∃ ρr : ℝ, 0 < ρr ∧
      ENNReal.ofReal (2 * ρr * S) * B ≤ ENNReal.ofReal (2 * ρ) := by
  obtain ⟨r, hr, h⟩ := referencePlanar_degree_parameter_choice S B.toReal (1 / (8 * ρ))
    hS ENNReal.toReal_nonneg (by positivity)
  refine ⟨r, hr, ?_⟩
  have hrb : 2 * r * S * B.toReal < 2 * ρ := by
    have hd : 0 < 8 * ρ := by positivity
    have hh := (div_lt_iff₀ hd).mp (by simpa [div_eq_mul_inv] using h)
    nlinarith
  rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r * S)]
  exact ENNReal.ofReal_le_ofReal hrb.le

end TiltedIsing.Impl.RG
