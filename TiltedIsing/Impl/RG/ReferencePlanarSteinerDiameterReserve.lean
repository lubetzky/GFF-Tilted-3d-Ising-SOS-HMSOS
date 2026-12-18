-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight

/-! # Paying a block-diameter reserve in the Steiner weight -/

public section

namespace TiltedIsing.Impl.RG

/-- The square-root diameter of a nonempty finite block is bounded by
its Steiner length, even when the connecting tree uses extra vertices. -/
theorem referenceUV_sqrt_diam_le_steinerLength {X : Type*} [PseudoMetricSpace X]
    (s : Finset X) (hs : s.Nonempty) :
    √(Metric.diam (s : Set X)) ≤ referenceUV_steinerLength s := by
  have h₀ := referenceUV_steinerLength_nonneg s hs
  rw [← Real.sqrt_sq h₀]
  apply Real.sqrt_le_sqrt
  apply Metric.diam_le_of_forall_dist_le (sq_nonneg _)
  intro x hx y hy
  have h := referenceUV_sqrt_dist_le_steinerLength (X := s) hx hy
  rw [← Real.sq_sqrt dist_nonneg]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- Increasing the exponent by half the reserve pays one exponential
factor in the square-root diameter of the incoming block. -/
theorem referenceUV_steinerWeight_mul_diameterReserve_le {X : Type*} [PseudoMetricSpace X]
    (s : Finset X) (hs : s.Nonempty) (κ c : ℝ) (hc : 0 ≤ c) :
    referenceUV_steinerWeight κ s * Real.exp (c * √(Metric.diam (s : Set X))) ≤
      referenceUV_steinerWeight (κ+c/2) s := by
  have h := mul_le_mul_of_nonneg_left (referenceUV_sqrt_diam_le_steinerLength s hs) hc
  unfold referenceUV_steinerWeight
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith only [h]

end TiltedIsing.Impl.RG
