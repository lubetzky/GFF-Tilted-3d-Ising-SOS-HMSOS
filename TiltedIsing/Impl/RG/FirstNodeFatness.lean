-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodePattern
public import TiltedIsing.Impl.Lozenge.GeometryFatness
import Mathlib.Tactic

/-! # Fatness at fixed patch thresholds

Infrastructure for Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]: a support fat at a larger radius
and a smaller error is eligible for the previously fixed patch choice.
-/

public section
open Classical Set Metric
namespace TiltedIsing.Impl.RG
open Lozenge

theorem firstNode_ballUnion_radius (S : Set GeometryPlane)
    {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    ballUnion S R = ballUnion (ballUnion S (R-r)) r := by
  symm
  change (⋃ c ∈ ballUnion S (R-r), ball c r) = _
  rw [← thickening_eq_biUnion_ball]
  unfold ballUnion
  simp_rw [thickening_iUnion, thickening_ball hr (by linarith : 0 < R-r),
    show r+(R-r) = R by ring]

/-- Increasing the error and decreasing the radius preserves the actual
union-of-balls fatness definition. -/
theorem firstNodeFat_mono {W : Set DiagonalPoint}
    {ε ε' R r : {x : ℝ // 0 < x}} (h : IsFat W ε R)
    (he : ε.val ≤ ε'.val) (hr : r.val ≤ R.val) : IsFat W ε' r := by
  obtain ⟨F,E,hW,⟨D,hF⟩,hE⟩ := h
  have herror := hE.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal he) le_rfl)
  rcases hr.eq_or_lt with heq | hlt
  · have hsub : r = R := Subtype.ext heq
    subst r
    exact ⟨F,E,hW,⟨D,hF⟩,herror⟩
  let S := diagonalEuclidean '' D
  have hF' : F = diagonalEuclidean ⁻¹' ballUnion S R.val := by
    rw [hF, preimage_ballUnion]
    congr 1
    exact (Set.preimage_image_eq D diagonalEuclidean_injective).symm
  refine ⟨F,E,hW,⟨diagonalEuclidean ⁻¹' ballUnion S (R.val-r.val),?_⟩,herror⟩
  rw [hF', firstNode_ballUnion_radius S r.property hlt, preimage_ballUnion]

/-- The actual fat coefficient gives a patch-eligible pattern once the
fixed geometric thresholds hold. No fatness premise is added to the
coefficient family. -/
theorem firstNodePattern_isFat_of_fat {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (P : RGPlanarPattern)
    (hP : D.planarFat β ξ P) (ε R : {x : ℝ // 0 < x})
    (he : D.epsilon β ≤ ε.val) (hr : R.val ≤ D.fatRadius β/2) :
    IsFat (coveredRegion ((firstNodePattern P).tiles : Set _)) ε R := by
  rw [firstNodePattern_region]
  exact firstNodeFat_mono (D.planar_fat_shape β hβ ξ hξ P hP).2 he hr

end TiltedIsing.Impl.RG
