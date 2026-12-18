-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveData
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointGeometry
import Mathlib.Tactic

/-! # Spatial rate of a covariance correction line -/

public section

namespace TiltedIsing.Impl.RG.P188

/-- A selected correction line pays its part of the output support tree.
The factor two is the traversal cost. The fourth root of two converts
the Euclidean support metric to the product norm of the shell bound. -/
theorem supportEdgeWeight_le_correctionLineWeight
    (a κ s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hκ : 2 * a * Real.sqrt (Real.sqrt 2) ≤ κ * Real.sqrt s)
    (u v : FieldOccurrence) :
    Real.exp (2 * a * occurrenceEdgeCost u v) ≤
      Real.exp (2 * a) * jetKernelOneStepLineWeight κ s (u.2 - v.2) := by
  let q := rgIntegerDisplacement (u.2 - v.2)
  have hq : q = ((u.2.1 : ℝ) - (v.2.1 : ℝ), (u.2.2 : ℝ) - (v.2.2 : ℝ)) := by
    ext <;> simp [q, rgIntegerDisplacement]
  have hmetric := Real.sqrt_le_sqrt (momentumNorm_le_sqrt_two_mul_productNorm q)
  rw [Real.sqrt_mul (Real.sqrt_nonneg 2)] at hmetric
  have hcost : Real.sqrt (1 + momentumNorm q) ≤ 1 + Real.sqrt (momentumNorm q) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt (momentumNorm_nonneg q), Real.sqrt_nonneg (momentumNorm q)]
  rw [jetKernelOneStepLineWeight, ← Real.exp_add, initialEndpoint_occurrenceEdgeCost_eq, ← hq]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ 2 * a * (1 + Real.sqrt (momentumNorm q)) := mul_le_mul_of_nonneg_left hcost (by positivity)
    _ ≤ 2 * a * (1 + Real.sqrt (Real.sqrt 2) * Real.sqrt ‖q‖) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hmetric 1) (by positivity)
    _ = 2 * a + (2 * a * Real.sqrt (Real.sqrt 2)) * Real.sqrt ‖q‖ := by ring
    _ ≤ 2 * a + (κ * Real.sqrt s) * Real.sqrt ‖q‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _)) _
    _ = _ := by rw [Real.sqrt_mul hs]; ring

end TiltedIsing.Impl.RG.P188
