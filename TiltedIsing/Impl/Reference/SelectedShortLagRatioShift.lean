-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedAllDepthComparison
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import Mathlib.Tactic

/-! # Incoming and outgoing divisor changes on the selected disc -/

public section

open Metric

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The native inverse carry comparison controls the adjacent incoming
ratios, including the UV ratio at the cut. The same disc also supplies
the outgoing inverse divisor change. -/
theorem selectedNativeShortLagRatioShift_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
        ∀ i j g, g ∈ ball (0 : ℂ) d →
          let D := packet7C3SelectedChart P i
          ‖nativeStepRatio D g (j+1) - nativeStepRatio D g j‖ ≤
            C * ‖g‖ * decay (1/2)^j ∧
          ‖nativeCarry D (j+1) g - nativeCarry D j g‖ ≤
            C * ‖g‖ * decay (1/2)^j := by
  obtain ⟨S, hS, hCarry⟩ := selectedNativeAllDepthComparison_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d₁, A, hd₁, hA, hAcarry⟩ := hCarry P hs
  obtain ⟨d₀, B, hd₀, hB, hUV⟩ := selectedNativeUV_kinetic_le P
  let d := min d₀ (min d₁ (1 / (2*A)))
  refine ⟨d, 8*A+B, lt_min hd₀ (lt_min hd₁ (by positivity)), by positivity, ?_⟩
  intro i j g hg D
  have hg₀ : ‖g‖ < d₀ := (mem_ball_zero_iff.mp hg).trans_le (min_le_left ..)
  have hg₁ : g ∈ ball (0 : ℂ) d₁ :=
    ball_subset_ball ((min_le_right ..).trans (min_le_left ..)) hg
  have hsmall : A * ‖g‖ ≤ 1/2 := by
    calc
      A * ‖g‖ ≤ A * (1 / (2*A)) := mul_le_mul_of_nonneg_left
        ((mem_ball_zero_iff.mp hg).le.trans ((min_le_right ..).trans (min_le_right ..))) hA.le
      _ = 1/2 := by field_simp
  have hCarryNear k := (hAcarry i).2.2 k g hg₁
  have hlow (k : ℕ) : 1/2 ≤ ‖nativeCarry D k g‖ := by
    have h := norm_sub_le (nativeCarry D k g) (nativeCarry D k g - 1)
    rw [sub_sub_cancel, norm_one] at h
    linarith [(hCarryNear k).1]
  have hdiv (k : ℕ) : ‖nativeDivisor D g (k+1)‖ ≤ 2 := by
    calc
      ‖nativeDivisor D g (k+1)‖ = ‖nativeCarry D k g‖⁻¹ := by
        rw [nativeCarry, norm_inv, inv_inv]
      _ ≤ (1/2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (hlow k)
      _ = 2 := by norm_num
  have hne (k : ℕ) : nativeDivisor D g (k+1) ≠ 0 := by
    intro hk
    have hh := hlow k
    norm_num [nativeCarry, hk] at hh
  have hScale (k : ℕ) : 0 ≤ ‖g‖ * decay (1/2)^k :=
    mul_nonneg (norm_nonneg _) (pow_nonneg (decay_pos _).le _)
  constructor
  · cases j with
    | zero =>
      have heq : nativeStepRatio D g 1 =
          nativeDivisor D g 1 * (1 - nativeCarry D 0 g) := by
        change _ = nativeDivisor D g 1 * (1 - (nativeDivisor D g 1)⁻¹)
        rw [mul_sub, mul_one, mul_inv_cancel₀ (hne 0)]
        change _ = (1 + nativeStepRatio D g 1) - 1
        rw [add_sub_cancel_left]
      have hOne : ‖nativeStepRatio D g 1‖ ≤ 2 * (A*‖g‖) := by
        rw [heq, norm_mul, norm_sub_rev]
        exact mul_le_mul (hdiv 0) (hCarryNear 0).1 (norm_nonneg _) (by norm_num)
      rw [pow_zero, mul_one]
      have h₀ := (hUV i g hg₀).1
      exact (norm_sub_le _ _).trans (by nlinarith [norm_nonneg g, hA.le])
    | succ k =>
      let x := nativeDivisor D g (k+2)
      let y := nativeDivisor D g (k+1)
      have hx : x ≠ 0 := hne (k+1)
      have hy : y ≠ 0 := hne k
      have heq : x - y = (y*x) * (nativeCarry D k g - nativeCarry D (k+1) g) := by
        change x - y = y*x*(y⁻¹-x⁻¹)
        field_simp
      have hRate : 1/2 ≤ decay (1/2) := by
        calc
          (1/2 : ℝ) = (2 : ℝ)^(-1 : ℝ) := by norm_num
          _ ≤ decay (1/2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      calc
        ‖nativeStepRatio D g (k+1+1) - nativeStepRatio D g (k+1)‖ = ‖x-y‖ := by
          change _ = ‖(1 + nativeStepRatio D g (k+1+1)) - (1 + nativeStepRatio D g (k+1))‖
          rw [add_sub_add_left_eq_sub]
        _ ≤ 4 * (A * ‖g‖ * decay (1/2)^k) := by
          rw [heq, norm_mul, norm_mul, norm_sub_rev]
          exact mul_le_mul
            (show ‖y‖*‖x‖ ≤ 4 from (mul_le_mul (hdiv k) (hdiv (k+1)) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
            (hCarryNear k).2 (norm_nonneg _) (by norm_num)
        _ ≤ (8*A+B) * ‖g‖ * decay (1/2)^(k+1) := by
          rw [pow_succ]
          calc
            _ = (8*A * ‖g‖ * decay (1/2)^k) * (1/2) := by ring
            _ ≤ ((8*A+B) * ‖g‖ * decay (1/2)^k) * decay (1/2) := by
              apply mul_le_mul _ hRate (by norm_num)
                (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (pow_nonneg (decay_pos _).le _))
              gcongr
              linarith [hA.le, hB.le]
            _ = _ := by ring
  · refine (hCarryNear j).2.trans ?_
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (show A ≤ 8*A+B by linarith [hA.le, hB.le]) (hScale j)

end TiltedIsing.Impl.Reference.Packet7R1
