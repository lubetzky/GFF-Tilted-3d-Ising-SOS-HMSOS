-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # History normalization on every even decorated degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The decorated normalization loss has a single positive history
threshold. In the indicated ball, every field ratio is nonzero and
its inverse square root costs at most the fixed per-field allowance.
Every even degree recovers the original integer power of the ratio,
independently of the square root chosen. -/
theorem decoratedNormalizationFactors_of_small (I : Type*) (loss : ℝ) (hloss : 0 < loss)
    (z : I → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1 - (2 : ℝ) ^ (-(2 * loss))) :
    0 < 1 - (2 : ℝ) ^ (-(2 * loss)) ∧
      (∀ i, 1 + z i ≠ 0) ∧
      ∃ ξ : I → ℂ, (∀ i, ‖ξ i‖ ≤ (2 : ℝ) ^ loss) ∧
        ∀ i (f : ℕ), Even f → (ξ i) ^ f = (1 + z i)⁻¹ ^ (f / 2) := by
  have hpow : 0 < (2 : ℝ) ^ (-(2 * loss)) := Real.rpow_pos_of_pos (by norm_num) _
  have hball : 0 < 1 - (2 : ℝ) ^ (-(2 * loss)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hratio (i : I) : (2 : ℝ) ^ (-(2 * loss)) ≤ ‖1 + z i‖ := by
    have h := norm_sub_le (1 + z i) (z i)
    rw [add_sub_cancel_right, norm_one] at h
    linarith [hz i]
  have hratio_pos (i : I) : 0 < ‖1 + z i‖ := hpow.trans_le (hratio i)
  refine ⟨hball, fun i => norm_pos_iff.mp (hratio_pos i), ?_⟩
  have hs (i : I) : ∃ ξ : ℂ, ξ ^ (2 : ℕ) = (1 + z i)⁻¹ :=
    IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < (2 : ℕ))
  choose ξ hξ using hs
  refine ⟨ξ, ?_, ?_⟩
  · intro i
    have hn := congrArg norm (hξ i)
    simp only [norm_pow, norm_inv] at hn
    have hh := (inv_le_inv₀ (hratio_pos i) hpow).mpr (hratio i)
    rw [← hn, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
      mul_comm (2 : ℝ) loss, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two] at hh
    nlinarith [norm_nonneg (ξ i), Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) loss]
  · intro i f hf
    obtain ⟨n, rfl⟩ := hf
    rw [← two_mul, pow_mul, hξ i]
    congr 1
    omega

end TiltedIsing.Impl.RG.Packet3
