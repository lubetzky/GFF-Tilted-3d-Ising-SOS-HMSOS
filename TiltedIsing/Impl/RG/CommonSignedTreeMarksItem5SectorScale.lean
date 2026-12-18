-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OutgoingScale

import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import Mathlib.Tactic

/-! # All-degree outgoing scale conversion for item 5

The per-word engineering loss is paid before summing over fermion
degrees. The remaining conversion factor depends only on source order.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem jointSectorMass_le_of_weights (U : SourceWord → Raw)
    {κ b s κ' b' s' c : ℝ} (hc : 0 ≤ c) (n m : ℕ)
    (h : ∀ (a : Fin n → JetLeg) (x : Fin (n + (m + 1)) → Pt),
      item5JointWeight κ b s a x ≤ c * item5JointWeight κ' b' s' a x) :
    jointSectorMass U κ b s n m ≤ ENNReal.ofReal c * jointSectorMass U κ' b' s' n m := by
  unfold jointSectorMass
  simp only [ENNReal.mul_iSup, ← ENNReal.tsum_mul_left]
  refine iSup_mono fun y => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun x => ?_
  let z := Fin.append x (anchor ∘ e.val)
  let v := ‖U (List.ofFn e.val) n a x‖
  change ENNReal.ofReal (v * (b ^ n / n.factorial) * s ^ (-engineeringDimension n (m + 1)) *
    s ^ jetWordOrder a * Real.exp (κ * conditionalRGPositionTreeLength s z)) ≤
    ENNReal.ofReal c *
      ENNReal.ofReal (v * (b' ^ n / n.factorial) * s' ^ (-engineeringDimension n (m + 1)) *
        s' ^ jetWordOrder a * Real.exp (κ' * conditionalRGPositionTreeLength s' z))
  rw [← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  simpa only [item5JointWeight, mul_assoc, mul_left_comm c v] using
    mul_le_mul_of_nonneg_left (h a z) (norm_nonneg (U (List.ofFn e.val) n a x))

/-- Narrowing the spatial and degree weights at a fixed scale can only
decrease the joint absolute mass. -/
theorem item5JointSectorMass_mono (U : SourceWord → Raw)
    {κ κ' b b' s : ℝ} (hκ : κ ≤ κ') (hb : 0 ≤ b) (hbb : b ≤ b') (hs : 0 < s)
    (n m : ℕ) :
    jointSectorMass U κ b s n m ≤ jointSectorMass U κ' b' s n m := by
  suffices h : jointSectorMass U κ b s n m ≤
      ENNReal.ofReal 1 * jointSectorMass U κ' b' s n m by simpa using h
  refine jointSectorMass_le_of_weights U zero_le_one n m fun a x => ?_
  rw [one_mul]
  unfold item5JointWeight
  have hb' := hb.trans hbb
  have hdegree : b ^ n / n.factorial ≤ b' ^ n / n.factorial :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hb hbb _) (by positivity)
  have hspace := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hκ (conditionalRGPositionTreeLength_nonneg s x))
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdegree (by positivity))
      (by positivity)) hspace (Real.exp_nonneg _) (by positivity)

/-- Convert from the outgoing scale to the manuscript scale in one
sector. The source index is predecessor of the actual positive order. -/
theorem item5JointSectorMass_double_le (U : SourceWord → Raw)
    (κ b s : ℝ) (hb : 0 ≤ b) (hs : 0 < s) (n m : ℕ) :
    jointSectorMass U κ b (2 * s) n m ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2)) *
        jointSectorMass U (Real.sqrt 2 * κ) ((2 : ℝ) ^ (5 / 2 : ℝ) * b) s n m :=
  jointSectorMass_le_of_weights U (Real.rpow_nonneg (by norm_num) _) n m
    (item5JointWeight_double_le κ b s hb hs)

/-- The conversion factor is independent of fermion degree. This
inequality converts the whole remainder sum at the intended weights. -/
theorem item5JointSectorMass_sum_double_le (U : SourceWord → Raw)
    (κ b s : ℝ) (hb : 0 ≤ b) (hs : 0 < s) (m : ℕ) :
    (∑' n, jointSectorMass U κ b (2 * s) n m) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2)) *
        (∑' n, jointSectorMass U (Real.sqrt 2 * κ) ((2 : ℝ) ^ (5 / 2 : ℝ) * b) s n m) := by
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun n => item5JointSectorMass_double_le U κ b s hb hs n m

end TiltedIsing.Impl.RG.Packet3
