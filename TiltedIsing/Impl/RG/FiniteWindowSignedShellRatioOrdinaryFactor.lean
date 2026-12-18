-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryEngineering
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorial.Basic

/-! # Factorial reserve for positive ordinary orders -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The connected-order normalization pays the factorial in the retained
tuple estimate, leaving a geometric price. -/
theorem stagedOrdinary_positiveOrder_factor_le {r : ℕ} {B Γ A : ℝ}
    (hB : 0 ≤ B) (hΓ : 0 < Γ) (hA : 16 * B / Γ ≤ A) :
    ‖((r + 1 : ℂ)⁻¹) * (r.factorial : ℂ)⁻¹‖ *
      (((r - 1).factorial : ℝ) / 4^(r+1) * ((16*B)/Γ)^r) ≤ A^r := by
  have hNorm : ‖((r+1 : ℂ)⁻¹) * (r.factorial : ℂ)⁻¹‖ ≤
      ((r-1).factorial : ℝ)⁻¹ := by
    rw [norm_mul, norm_inv, norm_inv, Complex.norm_natCast, ← Nat.cast_succ, Complex.norm_natCast]
    have h₀ : (1 : ℝ) ≤ (r+1 : ℕ) := by exact_mod_cast Nat.succ_pos r
    have h₁ : ((r-1).factorial : ℝ) ≤ r.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le r 1)
    calc
      _ ≤ 1 * ((r-1).factorial : ℝ)⁻¹ := mul_le_mul
        (inv_le_one_of_one_le₀ h₀) (inv_anti₀ (by positivity) h₁) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hC : 0 ≤ ((r - 1).factorial : ℝ) / 4^(r+1) * ((16*B)/Γ)^r := by positivity
  refine (mul_le_mul_of_nonneg_right hNorm hC).trans ?_
  have hCancel : ((r-1).factorial : ℝ)⁻¹ *
      (((r-1).factorial : ℝ) / 4^(r+1) * ((16*B)/Γ)^r) =
      ((16*B)/Γ)^r / 4^(r+1) := by
    have hne : ((r-1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hCancel]
  exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num : 1 ≤ (4 : ℝ)))).trans
    (pow_le_pow_left₀ (by positivity) hA _)

/-- Assemble a retained-word estimate after separating its connected-order
factor and the incoming engineering weight. -/
theorem stagedOrdinary_outgoing_sum_of_abstract_prices {K : Type*} (e : K → ℝ≥0∞)
    (M area target : ℝ≥0∞) (n E C Y A : ℝ) (r : ℕ)
    (hn : 0 ≤ n) (hE : 0 ≤ E) (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (hfactor : n * C ≤ A ^ r)
    (hprice : (∑' k, e k) ≤ M * (ENNReal.ofReal n * ENNReal.ofReal E) *
      ENNReal.ofReal (C * Y))
    (hengineering : area * (M * ENNReal.ofReal (E * Y)) = 4 * target) :
    area * (∑' k, e k) ≤ 4 * ENNReal.ofReal (A ^ r) * target := by
  have hbound : (∑' k, e k) ≤ M * ENNReal.ofReal (E * Y) * ENNReal.ofReal (A ^ r) := by
    refine hprice.trans ?_
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hE]
    calc
      _ = M * (ENNReal.ofReal E * ENNReal.ofReal Y) * (ENNReal.ofReal n * ENNReal.ofReal C) := by ac_rfl
      _ ≤ M * (ENNReal.ofReal E * ENNReal.ofReal Y) * ENNReal.ofReal (A ^ r) :=
        mul_le_mul' le_rfl (by rw [← ENNReal.ofReal_mul hn]; exact ENNReal.ofReal_le_ofReal hfactor)
  calc
    area * (∑' k, e k) ≤ area * (M * ENNReal.ofReal (E * Y) * ENNReal.ofReal (A ^ r)) :=
      mul_le_mul' le_rfl hbound
    _ = (area * (M * ENNReal.ofReal (E * Y))) * ENNReal.ofReal (A ^ r) := (mul_assoc area _ _).symm
    _ = 4 * ENNReal.ofReal (A ^ r) * target := by rw [hengineering]; ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
