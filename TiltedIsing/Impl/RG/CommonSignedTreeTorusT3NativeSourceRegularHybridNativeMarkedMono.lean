-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSourceMarkedSupport
import Mathlib.Tactic

/-! # Monotonicity of the marked bulk-source norm in the spatial weight

`firstBulkSourceMarkedNorm w a c ρ` weights every marked coefficient by `e^{a·len}` with
`len = anchoredTreeLength (marked support) ≥ 0`, so it is monotone in `a`. A trajectory whose
`spatialWeight` is at most the selector's `a` therefore inherits the selector's marked bound.
-/

public section

namespace TiltedIsing.Impl.RG

/-- The anchored tree length of a support containing a point is nonnegative. -/
theorem anchoredTreeLength_nonneg_of_mem_marked {S : Finset FieldOccurrence} {x : FieldOccurrence}
    (hx : x ∈ S) : 0 ≤ anchoredTreeLength S := by
  obtain ⟨T, _, hT, _⟩ := anchoredTreeLength_attains_minimum S ⟨x, hx⟩
  rw [hT, supportTreeCost]
  apply Finset.sum_nonneg
  intro e _
  induction e using Sym2.inductionOn with
  | hf x y => exact Real.sqrt_nonneg _

/-- **The marked bulk-source norm is monotone in the spatial weight.** -/
theorem firstBulkSourceMarkedNorm_mono_weight
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) {a a' : {x : ℝ // 0 < x}}
    (c : {x : ℝ // 0 < x}) (ρ : NNReal) (h : a.val ≤ a'.val) :
    firstBulkSourceMarkedNorm w a c ρ ≤ firstBulkSourceMarkedNorm w a' c ρ := by
  unfold firstBulkSourceMarkedNorm
  refine iSup_mono fun x => ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun m => ?_
  split_ifs with hx
  · refine ENNReal.ofReal_le_ofReal ?_
    have hlen := anchoredTreeLength_nonneg_of_mem_marked hx
    have hc : 0 < c.val := c.property
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hlen))
      (by positivity)
  · exact le_rfl

end TiltedIsing.Impl.RG

