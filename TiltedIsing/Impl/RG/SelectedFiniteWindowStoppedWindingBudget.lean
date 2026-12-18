-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMovingKineticEnvelope
import TiltedIsing.Impl.RG.CoefficientRgSourceShellSums

/-! # Accumulated winding budget on the finite-window calendar -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The dimensionless reciprocal sides have a bounded sum up to any
prefix of the joint stop. -/
theorem finiteWindow_sum_inv_scaledSide_le (w : Window) (H : ℕ)
    (hH : H ≤ jointStop w) :
    let T := packet7InitialRadius w.D / 2 * w.L
    (∑ j ∈ Finset.range H, (((2 : ℝ)^j)⁻¹ * T)⁻¹) ≤ 1 / 8 := by
  intro T
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  cases H with
  | zero => simp
  | succ H =>
    have hSide := finiteWindow_preStop_scaledSide_ge w (show H < jointStop w from hH)
    change 16 ≤ ((2 : ℝ)^H)⁻¹ * T at hSide
    have hPow : 16 * (2 : ℝ)^H ≤ T := by
      rw [← div_eq_inv_mul] at hSide
      exact (le_div_iff₀ (by positivity)).mp hSide
    calc
      _ = (∑ j ∈ Finset.range (H+1), (2 : ℝ)^j) / T := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
      _ = ((2 : ℝ)^(H+1) - 1) / T := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        norm_num
      _ ≤ 1 / 8 := by
        rw [div_le_iff₀ hT, pow_succ]
        linarith only [hPow]

/-- A stretched-exponential winding factor can be charged at every
ordinary shell of the same stopped window with one budget. -/
theorem finiteWindow_sum_windingFactor_le (w : Window) (H : ℕ)
    (hH : H ≤ jointStop w) {a S : ℝ} (ha : 0 < a) (hS : w.L ≤ S) :
    let σ := packet7InitialRadius w.D / 2
    (∑ j ∈ Finset.range H, Real.exp (-a * Real.sqrt (((2 : ℝ)^j)⁻¹ * (σ*S)))) ≤
      1 / (4 * a^2) := by
  intro σ
  let T := σ*w.L
  have hσ := packet7InitialRadius_half_pos w.D
  have hT : 0 < T := mul_pos hσ w.pos
  calc
    _ ≤ ∑ j ∈ Finset.range H, Real.exp (-a * Real.sqrt (((2 : ℝ)^j)⁻¹ * T)) := by
      apply Finset.sum_le_sum
      intro j _
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hσ.le)
          (by positivity))) (neg_nonpos.mpr ha.le)
    _ ≤ ∑ j ∈ Finset.range H, (2 / a^2) * (((2 : ℝ)^j)⁻¹ * T)⁻¹ := by
      apply Finset.sum_le_sum
      intro j _
      let x := ((2 : ℝ)^j)⁻¹ * T
      have hx : 0 < x := by dsimp only [x]; positivity
      have key := exp_neg_le_two_div_sq (mul_pos ha (Real.sqrt_pos.2 hx))
      change Real.exp (-a * Real.sqrt x) ≤ (2 / a^2) * x⁻¹
      rw [neg_mul]
      calc
        _ ≤ 2 / (a * Real.sqrt x)^2 := key
        _ = _ := by simp only [mul_pow, Real.sq_sqrt hx.le, div_eq_mul_inv, mul_inv, mul_assoc]
    _ = (2 / a^2) * (∑ j ∈ Finset.range H, (((2 : ℝ)^j)⁻¹ * T)⁻¹) :=
      (Finset.mul_sum ..).symm
    _ ≤ (2 / a^2) * (1 / 8) :=
      mul_le_mul_of_nonneg_left (finiteWindow_sum_inv_scaledSide_le w H hH) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
