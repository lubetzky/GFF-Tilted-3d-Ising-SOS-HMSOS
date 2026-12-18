-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartOutgoingDivisor
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import Mathlib.Tactic

/-! # Guarded causal comparison of the prescribed native and Taylor ratios -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- In the half-power weighted recurrence the earlier-ratio feedback
has total cost at most the geometric sum of the quarter-power decay.
The native guard is concluded at the next step and then used as an
input only at later steps. The fixed-ratio estimate and the Taylor
ratio-variation estimate supply the guarded recurrence. -/
theorem printedPrepared_causalRatioGuard_of_feedback
    (T N : ℕ → ℂ) (J : ℕ) {η g A C : ℝ}
    (hη : 0 ≤ η) (hg : 0 < g) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hsmall : 2 * A * η < g / 2)
    (hcontract : C * η^2 * (1 - (2 : ℝ)^(-(1 / 4 : ℝ)))⁻¹ ≤ 1 / 2)
    (hzero : N 0 = 0) (hT : ∀ k ≤ J + 1, ‖T k‖ ≤ g / 2)
    (hstep : ∀ j ≤ J, (∀ k ≤ j, ‖N k‖ < g) →
      ‖T (j + 1) - N (j + 1)‖ ≤
        A * η * Packet3.memory (1 / 2) j 0 +
          C * η^2 * ∑ k ∈ Finset.range j,
            Packet3.memory (3 / 4) j k * ‖T (k + 1) - N (k + 1)‖) :
    ∀ j ≤ J + 1, ‖N j‖ < g ∧
      (j ≤ J → ‖T (j + 1) - N (j + 1)‖ ≤ 2 * A * η * Packet3.memory (1 / 2) j 0) := by
  let a : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let b : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let M : ℝ := (1 - a / b)⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hab : a < b := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hdiv : a / b = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp only [a, b]
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hc : C * η^2 * M ≤ 1 / 2 := by
    simpa only [M, hdiv] using hcontract
  have hmem (j k : ℕ) : Packet3.memory (3 / 4) j k = a ^ (j - k) := by
    unfold Packet3.memory a
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hdec (j : ℕ) : Packet3.memory (1 / 2) j 0 = b ^ j := by
    unfold Packet3.memory b
    rw [Nat.sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hbase : ‖N 0‖ < g := by simpa [hzero] using hg
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hN : ∀ k ≤ j, ‖N k‖ < g := by
      intro k hk
      cases k with
      | zero => exact hbase
      | succ k =>
        have hd := (ih k (by omega) (by omega)).2 (by omega)
        rw [hdec] at hd
        have hp : b ^ k ≤ 1 := pow_le_one₀ hb.le hb1
        calc
          ‖N (k + 1)‖ = ‖T (k + 1) - (T (k + 1) - N (k + 1))‖ := by
            rw [sub_sub_cancel]
          _ ≤ ‖T (k + 1)‖ + ‖T (k + 1) - N (k + 1)‖ := norm_sub_le _ _
          _ ≤ g / 2 + 2 * A * η * b ^ k := add_le_add (hT _ (by omega)) hd
          _ < g := by
            have hh := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * A * η)
            linarith
    refine ⟨hN j le_rfl, ?_⟩
    intro hj'
    let S := ∑ k ∈ Finset.range j, Packet3.memory (3 / 4) j k * ‖T (k + 1) - N (k + 1)‖
    have hS : S ≤ (2 * A * η) * (M * b ^ j) := by
      calc
        S ≤ ∑ k ∈ Finset.range j, (2 * A * η) * (a ^ (j - k) * b ^ k) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkj := Finset.mem_range.mp hk
          have hd := (ih k hkj (by omega)).2 (by omega)
          rw [hdec] at hd
          rw [hmem, show (2 * A * η) * (a ^ (j - k) * b ^ k) =
            a ^ (j - k) * (2 * A * η * b ^ k) by ring]
          exact mul_le_mul_of_nonneg_left hd (by positivity)
        _ ≤ ∑ k ∈ Finset.range (j + 1), (2 * A * η) * (a ^ (j - k) * b ^ k) := by
          rw [Finset.sum_range_succ]
          exact le_add_of_nonneg_right (by positivity)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le ha.le hb hab j) (by positivity)
    rw [hdec]
    have hBound := hstep j hj' hN
    rw [hdec] at hBound
    change ‖T (j + 1) - N (j + 1)‖ ≤ A * η * b ^ j + C * η^2 * S at hBound
    have hs := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ C * η^2)
    refine hBound.trans ((add_le_add le_rfl hs).trans ?_)
    calc
      A * η * b ^ j + C * η ^ 2 * ((2 * A * η) * (M * b ^ j)) =
          A * η * b ^ j + (2 * A * η * b ^ j) * (C * η ^ 2 * M) := by ring
      _ ≤ A * η * b ^ j + (2 * A * η * b ^ j) * (1 / 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity))
      _ = _ := by ring

/-- The feedback and guard smallness can be chosen before the prefix.
This uses the full geometric cost of the weighted ratio variation. -/
theorem printedPrepared_causalRatio_smallness {g A C : ℝ}
    (hg : 0 < g) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ ε > 0, ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      2 * A * η < g / 2 ∧
      C * η^2 * (1 - (2 : ℝ)^(-(1 / 4 : ℝ)))⁻¹ ≤ 1 / 2 := by
  let M : ℝ := (1 - (2 : ℝ)^(-(1 / 4 : ℝ)))⁻¹
  have hM : 0 ≤ M := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : -(1 / 4 : ℝ) < 0)
    rw [Real.rpow_zero] at h
    exact inv_nonneg.mpr (sub_nonneg.mpr h.le)
  refine ⟨min 1 (min (g / (8 * (A + 1))) ((1 / 2 : ℝ) / (C * M + 1))),
    lt_min zero_lt_one (lt_min (by positivity) (by positivity)), ?_⟩
  intro η hη hε
  have hη1 : η ≤ 1 := hε.trans (min_le_left _ _)
  have hη2 : η ≤ g / (8 * (A + 1)) :=
    (hε.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη3 : η ≤ (1 / 2 : ℝ) / (C * M + 1) :=
    (hε.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hh := (le_div_iff₀ (by positivity : 0 < 8 * (A + 1))).mp hη2
  have hq := (le_div_iff₀ (by positivity : 0 < C * M + 1)).mp hη3
  refine ⟨by nlinarith, ?_⟩
  change C * η ^ 2 * M ≤ 1 / 2
  have hsq : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  calc
    C * η ^ 2 * M = (C * M) * η ^ 2 := by ring
    _ ≤ (C * M) * η := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ 1 / 2 := by nlinarith

/-- The quartic comparison charges the outgoing divisor on the full
raw quartic, including the propagated prescribed coupling. -/
theorem printedPrepared_quarticComparison_of_rawAndRatio
    (L l T N w : ℂ) (j : ℕ) {η Q M A : ℝ}
    (hη : 0 ≤ η) (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hT : ‖T‖ ≤ 1 / 2) (hN : ‖N‖ ≤ 1 / 2)
    (hraw : ‖L / 2 - l / 4‖ ≤ Q * η^2 * Packet3.memory (1 / 2) j 0)
    (hsize : ‖l / 4‖ ≤ M * η)
    (hratio : ‖T - N‖ ≤ 2 * A * η * Packet3.memory (1 / 2) j 0) :
    ‖quarticIncrement L T (w / 2) / 2 - quarticIncrement l N w / 4‖ ≤
      (4 * Q + 32 * M * A) * η^2 * Packet3.memory (1 / 2) j 0 := by
  have hm : 0 ≤ Packet3.memory (1 / 2) j 0 := by unfold Packet3.memory; positivity
  have hdiv := mul_le_mul hsize hratio (norm_nonneg (T - N)) (by positivity : 0 ≤ M * η)
  refine (chartQuarticIncrement_density_sub_le_of_outgoingRatios _ _ _ _ _ hT hN).trans ?_
  calc
    _ = 4 * ‖L / 2 - l / 4‖ + 16 * (‖l / 4‖ * ‖T - N‖) := by ring
    _ ≤ 4 * (Q * η^2 * Packet3.memory (1 / 2) j 0) +
          16 * ((M * η) * (2 * A * η * Packet3.memory (1 / 2) j 0)) :=
      add_le_add (mul_le_mul_of_nonneg_left hraw (by norm_num))
        (mul_le_mul_of_nonneg_left hdiv (by norm_num))
    _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT17Printed
