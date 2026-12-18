-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic

/-! # Putting the incoming diameter charge into the Steiner weight -/

public section

open scoped Pointwise

namespace TiltedIsing.Impl.RG

/-- The Steiner length pays the square root of the diameter of the
incoming block. The extra exponential charge can therefore be paid by
enlarging the block's Steiner exponent by `c/2`. -/
theorem referencePlanar_mul_diamReserve_steinerWeight_le
    {G : Type*} [PseudoMetricSpace G] [DecidableEq G]
    (X : Finset G) (hX : X.Nonempty) (κ c : ℝ) (hc : 0 ≤ c) :
    Real.exp (c * √(Metric.diam (X : Set G))) * referenceUV_steinerWeight κ X ≤
      referenceUV_steinerWeight (κ+c/2) X := by
  let b := referenceUV_steinerLength X
  have hb : 0 ≤ b := referenceUV_steinerLength_nonneg X hX
  have hd : √(Metric.diam (X : Set G)) ≤ b := by
    apply (Real.sqrt_le_iff).2 ⟨hb, ?_⟩
    apply Metric.diam_le_of_forall_dist_le (sq_nonneg b)
    intro a ha z hz
    have h := referenceUV_sqrt_dist_le_steinerLength
      (show a ∈ X from ha) (show z ∈ X from hz)
    exact ((Real.sqrt_le_iff).mp h).2
  unfold referenceUV_steinerWeight
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  change c * √(Metric.diam (X : Set G)) + 2*κ*b ≤ 2*(κ+c/2)*b
  nlinarith [mul_le_mul_of_nonneg_left hd hc]

/-- The winding reserve at shell scale `s` charges each incoming
block in its existing rescaled Steiner weight. -/
theorem referencePlanar_mul_scaledDiamReserve_steinerWeight_le
    (X : Finset (ℝ × ℝ)) (hX : X.Nonempty)
    (s κ c : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    let Y := X.image (fun u => s • u)
    Real.exp (c * √(s * Metric.diam (X : Set (ℝ × ℝ)))) * referenceUV_steinerWeight κ Y ≤
      referenceUV_steinerWeight (κ+c/2) Y := by
  intro Y
  have hY : (Y : Set (ℝ × ℝ)) = s • (X : Set (ℝ × ℝ)) := by
    rw [show (Y : Set (ℝ × ℝ)) = (fun u => s • u) '' (X : Set (ℝ × ℝ)) from Finset.coe_image]
    rfl
  have hd : Metric.diam (Y : Set (ℝ × ℝ)) = s * Metric.diam (X : Set (ℝ × ℝ)) := by
    rw [hY, diam_smul₀, Real.norm_eq_abs, abs_of_nonneg hs]
  rw [← hd]
  exact referencePlanar_mul_diamReserve_steinerWeight_le Y (hX.image _) κ c hc

end TiltedIsing.Impl.RG
