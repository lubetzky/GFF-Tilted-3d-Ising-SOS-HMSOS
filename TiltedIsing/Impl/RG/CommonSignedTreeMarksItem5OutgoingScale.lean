-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource

import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import Mathlib.Tactic

/-! # Conversion from the outgoing scale to the manuscript scale

 The dimension and derivative factors are converted at a
fixed complete word before taking the degree sum.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The pointwise weight of an ordered source coefficient used by the
joint sector mass, with source order (m). -/
noncomputable def item5JointWeight {n m : ℕ}
    (κ b s : ℝ) (a : Fin n → JetLeg) (x : Fin (n + m) → Pt) : ℝ :=
  (b ^ n / n.factorial) * s ^ (-engineeringDimension n m) * s ^ jetWordOrder a *
    Real.exp (κ * conditionalRGPositionTreeLength s x)

/-- At the manuscript's scale (2s) the engineering and derivative
factors give one exact dyadic factor and the spatial rate gains a square
root of two. -/
theorem item5JointWeight_double {n m : ℕ}
    (κ b s : ℝ) (hs : 0 < s) (a : Fin n → JetLeg) (x : Fin (n + m) → Pt) :
    item5JointWeight κ b (2 * s) a x =
      (2 : ℝ) ^ ((n : ℝ) / 2 + (jetWordOrder a : ℝ) + (m : ℝ) - 2) *
        item5JointWeight (Real.sqrt 2 * κ) b s a x := by
  have htree : conditionalRGPositionTreeLength (2 * s) x =
      Real.sqrt 2 * conditionalRGPositionTreeLength s x := by
    simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
      conditionalRGPositionTreeLength_mul_sq (Real.sqrt 2) s (Real.sqrt_nonneg _) x
  unfold item5JointWeight
  rw [htree, show κ * (Real.sqrt 2 * conditionalRGPositionTreeLength s x) =
    (Real.sqrt 2 * κ) * conditionalRGPositionTreeLength s x from by ring]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le, mul_pow]
  rw [show (n : ℝ) / 2 + (jetWordOrder a : ℝ) + (m : ℝ) - 2 =
    -engineeringDimension n m + (jetWordOrder a : ℝ) by unfold engineeringDimension; ring]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  ring

/-- Each derivative label has order at most two, so a single degree
reserve pays the scale conversion uniformly over the word. The factor
which depends on the source order can enter (C_m). -/
theorem item5JointWeight_double_le {n m : ℕ}
    (κ b s : ℝ) (hb : 0 ≤ b) (hs : 0 < s)
    (a : Fin n → JetLeg) (x : Fin (n + m) → Pt) :
    item5JointWeight κ b (2 * s) a x ≤
      (2 : ℝ) ^ ((m : ℝ) - 2) *
        item5JointWeight (Real.sqrt 2 * κ) (((2 : ℝ) ^ (5 / 2 : ℝ)) * b) s a x := by
  have ha : jetWordOrder a ≤ 2 * n := by
    calc
      jetWordOrder a ≤ ∑ _i : Fin n, 2 :=
        Finset.sum_le_sum fun i _ => (a i).2.property
      _ = 2 * n := by simp [mul_comm]
  have ha' : (jetWordOrder a : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast ha
  rw [item5JointWeight_double κ b s hs]
  calc
    _ ≤ (2 : ℝ) ^ ((5 / 2 : ℝ) * (n : ℝ) + ((m : ℝ) - 2)) *
        item5JointWeight (Real.sqrt 2 * κ) b s a x :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (by unfold item5JointWeight; positivity)
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      simp only [item5JointWeight, mul_pow]
      ring

end TiltedIsing.Impl.RG.Packet3
