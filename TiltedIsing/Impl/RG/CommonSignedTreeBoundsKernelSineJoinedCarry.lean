-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import TiltedIsing.Impl.RG.JetKernelCarry
import Mathlib.Tactic

/-! # Irrelevant carries in the joined spatial norm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- Reducing the scale decreases every joined cover cost. -/
theorem wickSpatialLength_sites_halve_le {n : ℕ} (s : ℝ) (hs : 0 < s)
    (x : Fin n → ℤ × ℤ) :
    wickSpatialLength (wickSpatialSites (s / 2) x) ≤ wickSpatialLength (wickSpatialSites s x) := by
  have hL : 0 ≤ wickSpatialLength (wickSpatialSites s x) :=
    (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
  refine (wickSpatialLength_sites_scale_le (by positivity) hs x).trans ?_
  apply mul_le_of_le_one_left hL
  exact Real.sqrt_le_one.mpr ((div_le_one hs).mpr (by linarith))

/-- An already irrelevant carry has the same `15/16` reserve in the
joined spatial norm. This uses the exact retained jet scale, including
the two powers of a quadratic carry and the one power of a quartic carry. -/
theorem wickJoinedNormAt_irrelevant_carry_bound {p} {K : JetKernel p}
    (hK : K.IsIrrelevant) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (κ b s : ℝ) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s) :
    wickJoinedNormAt (K.normalize ζ) κ b (s / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * wickJoinedNormAt K κ b s := by
  let c := (13 / 25 : ℝ)
  have hc : 0 ≤ c := by norm_num [c]
  have hcarry : wickJoinedNormAt (K.normalize ζ) κ b (s / 2) ≤
      ENNReal.ofReal c * wickJoinedNormAt K κ b s := by
    unfold wickJoinedNormAt
    simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
    apply ENNReal.tsum_le_tsum
    intro n
    apply ENNReal.tsum_le_tsum
    intro a
    apply ENNReal.tsum_le_tsum
    intro z
    let v := K.value (n + 2) a z.val
    by_cases hv : v = 0
    · simp [JetKernel.normalize, show K.value (n + 2) a z.val = 0 from hv]
    have hsupport : 2 ≤ n + 2 ∧ Even (n + 2) ∧
        InfraredBalancedLabels (fun i => (a i).1) := by
      by_contra h
      exact hv (K.support (n + 2) a h z.val)
    have hpow := jetCarry_dimensional_factor ζ hζ s hs (n + 2) (jetWordOrder a)
      hsupport.2.1 hsupport.1 (hK.wordOrder_ge hv)
    push_cast at hpow
    let w (u : ℝ) := Real.exp (κ * wickSpatialLength (wickSpatialSites u z.val))
    have hw : w (s / 2) ≤ w s :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (wickSpatialLength_sites_halve_le s hs z.val) hκ)
    let m := jetWordOrder a
    let aζ := ‖ζ⁻¹ ^ ((n + 2) / 2)‖
    let B (t : ℝ) := b ^ (n + 2) * t ^ ((n + 2 : ℝ) / 2 - 2)
    let J (t : ℝ) := t ^ m * w t
    let F := (Nat.factorial (n + 2) : ENNReal)⁻¹
    change ENNReal.ofReal (B (s / 2)) * F *
      ENNReal.ofReal (J (s / 2)) * ‖ζ⁻¹ ^ ((n + 2) / 2) * v‖ₑ ≤
      ENNReal.ofReal c * ENNReal.ofReal (B s) * F * ENNReal.ofReal (J s) * ‖v‖ₑ
    have hB (t : ℝ) (ht : 0 ≤ t) : 0 ≤ B t :=
      mul_nonneg (pow_nonneg hb _) (Real.rpow_nonneg ht _)
    have hJ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ J t :=
      mul_nonneg (pow_nonneg ht _) (Real.exp_nonneg _)
    rw [enorm_mul, ← ofReal_norm (ζ⁻¹ ^ ((n + 2) / 2))]
    calc
      _ = ENNReal.ofReal (B (s / 2) * J (s / 2) * aζ) * (F * ‖v‖ₑ) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (hB _ (by positivity)) (hJ _ (by positivity))),
          ENNReal.ofReal_mul (hB _ (by positivity))]
        dsimp only [aζ]
        ac_rfl
      _ ≤ ENNReal.ofReal (c * B s * J s) * (F * ‖v‖ₑ) := by
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        have hscale : (s / 2) ^ m = (1 / 2 : ℝ) ^ m * s ^ m := by
          rw [← mul_pow, show (1 / 2 : ℝ) * s = s / 2 by ring]
        dsimp only [B, J]
        rw [hscale]
        calc
          _ = b ^ (n + 2) * s ^ m *
              (((s / 2) ^ ((n + 2 : ℝ) / 2 - 2) * aζ * (1 / 2 : ℝ) ^ m) * w (s / 2)) := by ring
          _ ≤ b ^ (n + 2) * s ^ m * ((c * s ^ ((n + 2 : ℝ) / 2 - 2)) * w s) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpow hw (Real.exp_nonneg _) (mul_nonneg hc (Real.rpow_nonneg hs.le _)))
              (mul_nonneg (pow_nonneg hb _) (pow_nonneg hs.le _))
          _ = _ := by ring
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hc (hB s hs.le)), ENNReal.ofReal_mul hc]
        ac_rfl
  exact hcarry.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal jetCarry_reserve_le_rpow) _)

end TiltedIsing.Impl.RG.Packet3
