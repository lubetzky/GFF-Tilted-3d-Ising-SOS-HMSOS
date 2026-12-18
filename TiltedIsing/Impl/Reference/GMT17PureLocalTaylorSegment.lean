-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalization
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatialRows
import Mathlib.Tactic

/-! # Geometry of the nearest Taylor segment on the square torus

The interpolation point travels between the two endpoint classes by
the shortest displacement. The same distance appears in the diameter
estimate and in the rescaled sampling envelope.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- Map an adapted plane point to its class on the square torus. -/
def taylorTorusPoint (L : ℝ) (x : ℝ × ℝ) : AddCircle L × AddCircle L :=
  (↑x.1, ↑x.2)

/-- The product torus uses the maximal shortest coordinate distance. -/
theorem dist_taylorTorusPoint {L : ℝ} (hL : 0 < L) (x y : ℝ × ℝ) :
    dist (taylorTorusPoint L x) (taylorTorusPoint L y) = quotientRadius L (y - x) := by
  rw [dist_comm, Prod.dist_eq]
  simp only [taylorTorusPoint, dist_eq_norm, ← QuotientAddGroup.mk_sub,
    norm_addCircle_eq_circDist hL, quotientRadius, Prod.fst_sub, Prod.snd_sub]

/-- Adding an integer period does not change the distance to the origin. -/
theorem quotientRadius_add_period (L : ℝ) (x : ℝ × ℝ) (z : ℤ × ℤ) :
    quotientRadius L (x + (L * (z.1 : ℝ), L * (z.2 : ℝ))) = quotientRadius L x := by
  change max (circDist L (x.1 + L * (z.1 : ℝ))) (circDist L (x.2 + L * (z.2 : ℝ))) = _
  have h (u : ℝ) (m : ℤ) : circDist L (u + L * (m : ℝ)) = circDist L u := by
    simpa only [Int.cast_neg, mul_neg, sub_neg_eq_add] using circDist_sub_int_mul L u (-m)
  rw [h, h]
  rfl

/-- The displacements from the endpoints to the Taylor segment are
bounded by the corresponding fractions of the shortest endpoint distance. -/
theorem taylorTorusPoint_segment_dist_le {L : ℝ} (hL : 0 < L) (x y : ℝ × ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    let d := nearestTaylorDisplacement L (y - x)
    let p := taylorTorusPoint L (x + τ • d)
    let a := taylorTorusPoint L x
    let b := taylorTorusPoint L y
    dist a p ≤ τ * dist a b ∧ dist b p ≤ (1 - τ) * dist a b := by
  dsimp only
  let d := nearestTaylorDisplacement L (y - x)
  let z := nearestTaylorPeriod L (y - x)
  let period := (L * (z.1 : ℝ), L * (z.2 : ℝ))
  have hd : ‖d‖ = quotientRadius L (y - x) := norm_nearestTaylorDisplacement hL _
  have hmove : y - (x + τ • d) = (1 - τ) • d + period := by
    rw [sub_smul, one_smul]
    have he : y - x = d + period := by
      dsimp only [d, nearestTaylorDisplacement, z, period]
      abel
    rw [← sub_sub, he]
    abel
  constructor
  · rw [dist_taylorTorusPoint hL, dist_taylorTorusPoint hL, ← hd]
    have h : x + τ • d - x = τ • d := by abel
    rw [h]
    exact (quotientRadius_le_norm _ _).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg hτ.1])
  · rw [dist_comm (taylorTorusPoint L y), dist_taylorTorusPoint hL, dist_taylorTorusPoint hL,
      ← hd, hmove, quotientRadius_add_period]
    exact (quotientRadius_le_norm _ _).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2)])

/-- Simultaneously rescale the distance and the period. -/
theorem quotientRadius_div (L : ℝ) (x : ℝ × ℝ) {a : ℝ} (ha : 0 < a) :
    quotientRadius (L / a) (a⁻¹ • x) = quotientRadius L x / a := by
  simp only [quotientRadius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← div_eq_inv_mul,
    circDist_div L _ ha]
  simp only [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr ha.le)]

end TiltedIsing.Impl.Reference.GMT20Parameters
