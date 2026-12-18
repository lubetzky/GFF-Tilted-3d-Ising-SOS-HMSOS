-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Numerical reserve for outgoing ordinary prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The outgoing field division leaves enough degree-weight reserve for both
the retained tuple and unary estimates. -/
theorem stagedOrdinary_outgoing_degree_reserves {H Γ₁ Γ₂ x : ℝ}
    (hxBound : x ≤ 9 / 8)
    (hH : 16 * Real.sqrt (max Γ₁ Γ₂) ≤ H) :
    0 ≤ H * Real.sqrt (x / 2) ∧
      H * Real.sqrt (x / 2) + 4 * Real.sqrt Γ₁ ≤ H ∧
      H * Real.sqrt (x / 2) + Real.sqrt Γ₂ ≤ H := by
  have hH₀ : 0 ≤ H := (by positivity : 0 ≤ 16 * Real.sqrt (max Γ₁ Γ₂)).trans hH
  have hs : Real.sqrt (x / 2) ≤ 3 / 4 := by
    have h := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hxBound (by norm_num : 0 ≤ (2 : ℝ)))
    have heq : Real.sqrt ((9 / 8 : ℝ) / 2) = 3 / 4 := by
      rw [show (9 / 8 : ℝ) / 2 = (3 / 4)^2 by norm_num,
        Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)]
    simpa only [heq] using h
  have ha := mul_le_mul_of_nonneg_left hs hH₀
  have h₁ := Real.sqrt_le_sqrt (le_max_left Γ₁ Γ₂)
  have h₂ := Real.sqrt_le_sqrt (le_max_right Γ₁ Γ₂)
  refine ⟨mul_nonneg hH₀ (Real.sqrt_nonneg _), ?_, ?_⟩ <;>
    linarith [Real.sqrt_nonneg Γ₂]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
