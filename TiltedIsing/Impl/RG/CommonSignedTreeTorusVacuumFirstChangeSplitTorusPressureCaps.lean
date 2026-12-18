-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusEndpointSplit
import Mathlib.Tactic

/-! # Numerical pressure reserves on native torus endpoint costs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal

/-- This is the cost of a native endpoint after its complete-stencil and
incomplete-stencil contributions are estimated. The patch determinant
is the original torus determinant. -/
@[expose] noncomputable def vacuumTorusReservedEndpointCost
    (t η M : ℝ) (n bad : ℕ) (coeff det : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (t*n) *
    (coeff / det * (Real.exp (η*n) * (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^bad)))

/-- Thin words and free edges use the unit patch. The cost of treating
every slot as incomplete is a fixed factor per edge. -/
theorem vacuumTorusReservedEndpointCost_thin_le
    {t η M c₀ R : ℝ} (hη : 0 < η) (ht : 0 ≤ t) (hR : 0 ≤ R)
    {n bad : ℕ} (hbad : bad ≤ n) (hc : c₀ ≤ R^(2*n)) :
    let K := Real.exp (t+η) * (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))
    vacuumTorusReservedEndpointCost t η M n bad c₀ 1 ≤ ENNReal.ofReal ((K * R)^(2*n)) := by
  intro K
  let A := 1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (add_nonneg ht hη.le)) hA
  apply ENNReal.ofReal_le_ofReal
  rw [div_one]
  calc
    _ ≤ Real.exp (t*n) * (R^(2*n) * (Real.exp (η*n) * A^n)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hc (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hbad) (Real.exp_nonneg _))
          (by positivity) (pow_nonneg hR _)) (Real.exp_nonneg _)
    _ = K^n * R^(2*n) := by
      dsimp only [K]
      change _ = (Real.exp (t+η) * A)^n * R^(2*n)
      rw [mul_pow, ← Real.exp_nat_mul]
      rw [show (n : ℝ) * (t+η) = t*n + η*n by ring, Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_pow K R]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (by omega : n ≤ 2*n)) (pow_nonneg hR _)

/-- A selected fat patch with pressure gain and a small incomplete set
leaves a strict negative exponent even after spending the size reserve. -/
theorem vacuumTorusReservedEndpointCost_fat_le
    {t η M p ε δ : ℝ} (hη : 0 < η)
    {n bad : ℕ} {coeff det : ℝ} (hcoeff : 0 ≤ coeff) :
    let A := 1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)
    coeff ≤ Real.exp (2*ε*n) →
    Real.exp ((p-δ)*n) ≤ det →
    (bad : ℝ) ≤ δ*n →
    t + η + 2*ε + δ*(1+Real.log A) ≤ p/2 →
    vacuumTorusReservedEndpointCost t η M n bad coeff det ≤ ENNReal.ofReal (Real.exp (-(p/2)*n)) := by
  intro A hcoef hdet hbad hmargin
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hlog := Real.log_nonneg hA
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (t*n) * (coeff / det * (Real.exp (η*n) * A^bad)) ≤ _
  have hpow : A^bad ≤ Real.exp ((δ*n)*Real.log A) := by
    calc
      _ = Real.exp ((bad : ℝ)*Real.log A) := by rw [Real.exp_nat_mul, Real.exp_log hA₀]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hbad hlog)
  have hquot : coeff / det ≤ Real.exp ((2*ε-(p-δ))*n) := by
    calc
      _ ≤ Real.exp (2*ε*n) / Real.exp ((p-δ)*n) :=
        (div_le_div_of_nonneg_left hcoeff (Real.exp_pos _) hdet).trans
          (div_le_div_of_nonneg_right hcoef (Real.exp_nonneg _))
      _ = _ := by rw [← Real.exp_sub]; congr 1; ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hquot
    (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)) (by positivity) (Real.exp_nonneg _))
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith only [mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg (α := ℝ) n)]

end TiltedIsing.Impl.RG.Packet3

