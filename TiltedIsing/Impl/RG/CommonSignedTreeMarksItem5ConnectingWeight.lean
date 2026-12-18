-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointCover

import Mathlib.Tactic

/-! # A spatial reserve on a selected signed source row -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The fixed-position cost between two retained terminals is kept in
addition to the joint spatial cover. The combined rate is applied once
to each child and each Wick tree line. This accounts for spatial weight
before any positions are summed. -/
theorem item5_jointCover_connectingWeight_le_of_history {r q n m : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (s κ τ : ℝ) (hs : 0 ≤ s) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (x : Fin (q + q + n) → Pt) (y : Fin m → Pt) (owner : Fin m → Fin (r + 1)) :
    let S := wickSpatialSites s (Fin.append (fun i => x (Fin.natAdd (q + q) i)) y)
    ∀ u ∈ S, ∀ v ∈ S,
      Real.exp (κ * wickSpatialLength S) * Real.exp (τ * Real.sqrt (dist u v)) ≤
        (∏ i, Real.exp ((κ + τ) * wickSpatialLength (item5ChildSites a s x y owner i))) *
          ∏ k, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
            (wickLineSites h.2.val x k).1 (wickLineSites h.2.val x k).2) := by
  intro S u hu v hv
  have hdist : Real.sqrt (dist u v) ≤ wickSpatialLength S :=
    (Real.sqrt_le_sqrt (Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hu hv)).trans
      (sqrt_diam_le_wickSpatialLength S)
  have hcov := item5_wickSpatialLength_joint_le_of_history a h s hs x y owner
  change wickSpatialLength S ≤ _ at hcov
  rw [← Real.exp_add, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (κ + τ) * wickSpatialLength S := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist hτ)
    _ ≤ _ := by
      simpa only [mul_add, Finset.mul_sum] using
        mul_le_mul_of_nonneg_left hcov (add_nonneg hκ hτ)

end TiltedIsing.Impl.RG.Packet3
