-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- A common placement translation leaves a word's diameter unchanged.
The incoming weight at the larger exponent pays the winding charge
on any subset of its slots. -/
theorem wardEndpoint_winding_weight_le
    {I J : Type*} [Fintype J] [Nonempty J] (y : J → ℝ × ℝ) (pick : I → J)
    (v : ℝ × ℝ) (R κ a : ℝ) (hR : 0 < R) (ha : 0 ≤ a) :
    let len := Real.sqrt (R * Metric.diam (Set.range fun i => y (pick i) + v))
    referencePlanar_steinerWeight κ (R • y) * ENNReal.ofReal (Real.exp (a*len)) ≤
      referencePlanar_steinerWeight (κ+a/2) (R • y) := by
  classical
  intro len
  let X := Finset.univ.image (R • y)
  let ℓ := referenceUV_steinerLength X
  have hX : X.Nonempty := Finset.univ_nonempty.image _
  have hℓ : 0 ≤ ℓ := referenceUV_steinerLength_nonneg _ hX
  have hd : Metric.diam (Set.range fun i => y (pick i) + v) ≤ ℓ^2/R := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    apply (le_div_iff₀ hR).2
    have hi : R • y (pick i) ∈ X := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hj : R • y (pick j) ∈ X := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have he : dist (R • y (pick i)) (R • y (pick j)) =
        dist (y (pick i) + v) (y (pick j) + v) * R := by
      simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
        add_sub_add_right_eq_sub, mul_comm]
    rw [← he, ← Real.sq_sqrt dist_nonneg]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (referenceUV_sqrt_dist_le_steinerLength hi hj) 2
  have hLen : len ≤ ℓ := by
    apply (Real.sqrt_le_left hℓ).2
    exact (mul_le_mul_of_nonneg_left hd hR.le).trans_eq (by field_simp)
  let p := (1 + Metric.diam (X : Set (ℝ × ℝ)))^2
  change ENNReal.ofReal (p * Real.exp (2*κ*ℓ)) * ENNReal.ofReal (Real.exp (a*len)) ≤
    ENNReal.ofReal (p * Real.exp (2*(κ+a/2)*ℓ))
  rw [← ENNReal.ofReal_mul (by dsimp only [p]; positivity), mul_assoc, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by dsimp only [p]; positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hLen ha]

end TiltedIsing.Impl.RG.Weak51.WardMerger
