-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Paths

import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelDecoratedNormalization
import Mathlib.Tactic

/-! # The source-pinned mass of an identity carry in the new units -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_normalization_norm_le (z : ℂ) (n : ℕ) (hn : Even n)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (hz : ‖z‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ))) :
    ‖(1 + z)⁻¹ ^ (n / 2)‖ ≤ (2 : ℝ) ^ (ℓ * n) := by
  obtain ⟨_, _, ξ, hξ, he⟩ :=
    decoratedNormalizationFactors_of_small Unit ℓ hℓ (fun _ => z) (fun _ => hz)
  rw [← he () n hn, norm_pow, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hξ ()) _

/-- See the proof of Lemma 5.32 [`lem:marked-source-comparison`]. An identity carry across one dyadic shell,
including its incoming normalization, pays the available 7/8 in the
joint mass. In the marginal bilinear, the support condition is the
one-jet gain of the fixed source trim. Other positive sectors supply
the gain through the engineering dimension alone. -/
theorem item5_normalizedCarry_jointSectorMass
    (U : SourceWord → Raw) (n m : ℕ) (hn : 2 ≤ n) (he : Even n)
    (κ b s ℓ : ℝ) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1 / 192)
    (z : ℂ) (hz : ‖z‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)))
    (htrim : n = 2 → m = 0 → ∀ e a x, jetWordOrder a = 0 → U e n a x = 0) :
    jointSectorMass (fun e => sourceRGRawNormalize (1 + z) (U e)) κ b (s / 2) n m ≤
      ENNReal.ofReal (memory (7 / 8) 1 0) * jointSectorMass U κ b s n m := by
  have ht : 0 < s / 2 := by positivity
  have hnz := item5_normalization_norm_le z n he ℓ hℓ hz
  have hmem : memory (7 / 8) 1 0 = (2 : ℝ) ^ (-(7 / 8) : ℝ) := by norm_num [memory]
  rw [hmem]
  unfold jointSectorMass
  rw [ENNReal.mul_iSup]
  refine iSup_le fun y => le_iSup_of_le y ?_
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun a =>
    ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hzero : U (List.ofFn e.val) n a x = 0
  · rw [sourceRGRawNormalize, hzero, mul_zero, norm_zero]
    simp only [zero_mul, mul_zero, le_refl]
  have hgain : sourceGain n (m + 1) ≤
      -engineeringDimension n (m + 1) + (jetWordOrder a : ℝ) := by
    unfold sourceGain engineeringDimension
    split_ifs with hborder
    · have hm : m = 0 := by omega
      have hj : 1 ≤ jetWordOrder a := by
        by_contra hh
        exact hzero (htrim hborder.1 hm _ _ _ (by omega))
      have hj' : (1 : ℝ) ≤ jetWordOrder a := by exact_mod_cast hj
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) (jetWordOrder a)]
  have hdegree := item5_sourceDegree_reserve n (m + 1) hn he (by omega) ℓ hℓ'
  have hgap : (7 / 8 : ℝ) ≤
      -engineeringDimension n (m + 1) + (jetWordOrder a : ℝ) - ℓ * n := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let d := -engineeringDimension n (m + 1)
  let o : ℝ := jetWordOrder a
  have hscl : (2 : ℝ) ^ (ℓ * n) *
        ((s / 2) ^ d * (s / 2) ^ jetWordOrder a) ≤
      (2 : ℝ) ^ (-(7 / 8) : ℝ) * (s ^ d * s ^ jetWordOrder a) := by
    have hp : (2 : ℝ) ^ ((ℓ * n) - (d + o)) ≤ (2 : ℝ) ^ (-(7 / 8) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [d, o]; linarith)
    have hfactor : (2 : ℝ) ^ (ℓ * n) *
          ((s / 2) ^ d * (s / 2) ^ jetWordOrder a) =
        (2 : ℝ) ^ ((ℓ * n) - (d + o)) * (s ^ d * s ^ jetWordOrder a) := by
      rw [← Real.rpow_natCast (s / 2), ← Real.rpow_natCast s, ← Real.rpow_add ht,
        ← Real.rpow_add hs, Real.div_rpow hs.le (by norm_num), Real.rpow_sub (by norm_num)]
      ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  let A := Fin.append x (anchor ∘ e.val)
  have hspace : Real.exp (κ * conditionalRGPositionTreeLength (s / 2) A) ≤
      Real.exp (κ * conditionalRGPositionTreeLength s A) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (conditionalRGPositionTreeLength_mono (by linarith : s / 2 ≤ s) A) hκ)
  rw [sourceRGRawNormalize, norm_mul]
  change ‖(1 + z)⁻¹ ^ (n / 2)‖ * ‖U (List.ofFn e.val) n a x‖ *
      (b ^ n / n.factorial) * (s / 2) ^ d * (s / 2) ^ jetWordOrder a *
      Real.exp (κ * conditionalRGPositionTreeLength (s / 2) A) ≤ _
  calc
    _ = (‖(1 + z)⁻¹ ^ (n / 2)‖ * ((s / 2) ^ d * (s / 2) ^ jetWordOrder a)) *
          (‖U (List.ofFn e.val) n a x‖ * (b ^ n / n.factorial)) *
          Real.exp (κ * conditionalRGPositionTreeLength (s / 2) A) := by ring
    _ ≤ ((2 : ℝ) ^ (-(7 / 8) : ℝ) * (s ^ d * s ^ jetWordOrder a)) *
          (‖U (List.ofFn e.val) n a x‖ * (b ^ n / n.factorial)) *
          Real.exp (κ * conditionalRGPositionTreeLength s A) := by
      have hc := (mul_le_mul_of_nonneg_right hnz (by positivity :
        0 ≤ (s / 2) ^ d * (s / 2) ^ jetWordOrder a)).trans hscl
      exact mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) hspace
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
