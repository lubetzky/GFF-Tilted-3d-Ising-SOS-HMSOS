-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # The degree-uniform reserve in the short-memory tree sum

The numerical estimates in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. This module does not assume
or assert the cited determinant-tree summation theorem.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The localization gains `r(2)=2`, `r(4)=1`, `r(f)=0` for `f≥6`
in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] def shortMemoryLocalizationGain (f : ℕ) : ℕ :=
  if f = 2 then 2 else if f = 4 then 1 else 0

/-- The uniform choice `Cε≤1/96` controls every even field degree.
No degree cutoff is introduced. -/
theorem shortMemory_degree_uniform_reserve (f : ℕ) (hf : Even f) (hf₂ : 2 ≤ f)
    {loss : ℝ} (hloss : loss ≤ 1 / 96) :
    15 / 16 ≤ (f : ℝ) / 2 + shortMemoryLocalizationGain f - 2 - loss * f := by
  by_cases hf₀ : f = 2
  · subst f
    norm_num [shortMemoryLocalizationGain]
    linarith
  by_cases hf₄ : f = 4
  · subst f
    norm_num [shortMemoryLocalizationGain]
    linarith
  have hf₆ : 6 ≤ f := by
    obtain ⟨n, hn⟩ := hf
    omega
  have hfr : (6 : ℝ) ≤ f := by exact_mod_cast hf₆
  have hmul := mul_le_mul_of_nonneg_right hloss (Nat.cast_nonneg f : (0 : ℝ) ≤ f)
  simp only [shortMemoryLocalizationGain, if_neg hf₀, if_neg hf₄, Nat.cast_zero]
  nlinarith

/-- The unnormalized scaling dimension at every nonconstant internal
vertex is at most minus one (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem shortMemory_internal_dimension_neg (f : ℕ) (hf : Even f) (hf₂ : 2 ≤ f) :
    (2 : ℝ) - (f : ℝ) / 2 - shortMemoryLocalizationGain f ≤ -1 := by
  have hh := shortMemory_degree_uniform_reserve f hf hf₂ (loss := 1 / 96) (by rfl)
  by_cases hf₀ : f = 2
  · subst f; norm_num [shortMemoryLocalizationGain]
  by_cases hf₄ : f = 4
  · subst f; norm_num [shortMemoryLocalizationGain]
  have hf₆ : 6 ≤ f := by obtain ⟨n, hn⟩ := hf; omega
  have hfr : (6 : ℝ) ≤ f := by exact_mod_cast hf₆
  simp only [shortMemoryLocalizationGain, if_neg hf₀, if_neg hf₄, Nat.cast_zero]
  linarith

/-- Reserving `α=7/8` from the chain decay leaves a strictly summable
`1/16` exponent, as in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem shortMemory_chain_reserve (d : ℕ) :
    (2 : ℝ) ^ (-((15 / 16 : ℝ) * (d : ℝ))) =
      (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ))) *
        ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  unfold recursionDerivativeExponent
  ring

/-- The remaining chain-scale sum is finite without a chain-length cutoff.
-/
theorem shortMemory_chain_residual_summable :
    Summable (fun d : ℕ => ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ d) := by
  apply summable_geometric_of_norm_lt_one
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

end TiltedIsing.Impl.RG
