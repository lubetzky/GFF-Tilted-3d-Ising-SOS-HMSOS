-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic

/-! # A common exponential for the three finite-size history errors -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The finite-size forcing has a single decay exponent in the
capped spatial scale. This also gives the scale-independent UV
forcing when the spatial scale is capped at one. -/
theorem referencePlanar_p115_commonFiniteSizeForcing
    (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∃ c > 0, ∀ (L s σ : ℝ), 0 ≤ L → 0 ≤ σ → σ ≤ s →
      ENNReal.ofReal (Real.exp (-c₁ * √(s * L))) ≤ ENNReal.ofReal (Real.exp (-c * √(σ * L))) ∧
      ENNReal.ofReal (Real.exp (-c₂ * √(σ * (L/4)))) ≤ ENNReal.ofReal (Real.exp (-c * √(σ * L))) ∧
      ENNReal.ofReal (Real.exp (-c₃ * √(s * (L/2)))) ≤ ENNReal.ofReal (Real.exp (-c * √(σ * L))) := by
  let c := min c₁ (min c₂ c₃) / 2
  have hc : 0 < c := half_pos (lt_min hc₁ (lt_min hc₂ hc₃))
  have hc₁' : c ≤ c₁ := (half_le_self (lt_min hc₁ (lt_min hc₂ hc₃)).le).trans (min_le_left _ _)
  have hc_eq : 2*c = min c₁ (min c₂ c₃) := by dsimp [c]; ring
  have hc₂' : 2*c ≤ c₂ := hc_eq.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₃' : 2*c ≤ c₃ := hc_eq.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, hc, ?_⟩
  intro L s σ hL hσ hσs
  have hs : 0 ≤ s := hσ.trans hσs
  have hscale : √(σ*(L/4)) = √(σ*L)/2 := by
    rw [← mul_div_assoc, Real.sqrt_div (mul_nonneg hσ hL), show √(4 : ℝ) = 2 by norm_num]
  have hfirst : √(σ*L) ≤ √(s*L) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hσs hL)
  have hthird : √(σ*(L/4)) ≤ √(s*(L/2)) := by
    apply Real.sqrt_le_sqrt
    exact (mul_le_mul_of_nonneg_right hσs (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hs)
  have h1 : c*√(σ*L) ≤ c₁*√(s*L) :=
    mul_le_mul hc₁' hfirst (Real.sqrt_nonneg _) hc₁.le
  have h2 : c*√(σ*L) ≤ c₂*√(σ*(L/4)) := by
    calc
      _ = (2*c)*√(σ*(L/4)) := by rw [hscale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc₂' (Real.sqrt_nonneg _)
  have h3 : c*√(σ*L) ≤ c₃*√(s*(L/2)) := by
    calc
      _ = (2*c)*√(σ*(L/4)) := by rw [hscale]; ring
      _ ≤ _ := mul_le_mul hc₃' hthird (Real.sqrt_nonneg _) hc₃.le
  exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)),
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)),
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))⟩

end TiltedIsing.Impl.RG
