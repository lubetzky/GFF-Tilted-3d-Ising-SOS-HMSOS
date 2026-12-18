-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalFatProjection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Sorting rotation preserves planar fatness

The physical coordinate rotation at §2 [`sec:tetris`] is a Euclidean
isometry. This supplies the unchanged fatness parameters at §4.1.1 [`sec:canonical-extension`].
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Set MeasureTheory
noncomputable section

/-- Sorting rotation conjugated to the orthonormal diagonal plane. -/
def canonicalEuclideanRotation : GeometryPlane ≃ₗᵢ[ℝ] GeometryPlane where
  toFun x := diagonalEuclideanEquiv (sortingPlaneRotation (diagonalEuclideanEquiv.symm x))
  invFun x := diagonalEuclideanEquiv (sortingPlaneRotation
    (sortingPlaneRotation (diagonalEuclideanEquiv.symm x)))
  left_inv x := by simp only [ContinuousLinearEquiv.symm_apply_apply,sortingPlaneRotation_cube,
    ContinuousLinearEquiv.apply_symm_apply]
  right_inv x := by simp only [ContinuousLinearEquiv.symm_apply_apply,sortingPlaneRotation_cube,
    ContinuousLinearEquiv.apply_symm_apply]
  map_add' x y := by simp only [map_add]
  map_smul' a x := by simp only [map_smul, RingHom.id_apply]
  norm_map' x := by
    change ‖diagonalEuclideanEquiv (sortingPlaneRotation (diagonalEuclideanEquiv.symm x))‖ = ‖x‖
    have h := periodDistance_sortingRotation (diagonalEuclideanEquiv.symm x) 0
    simpa only [periodDistance_eq_orthonormal_dist,map_zero,
      ContinuousLinearEquiv.apply_symm_apply,dist_zero_right] using h

/-- Area is unchanged on every set, including nonmeasurable remainders. -/
theorem canonicalArea_sortingRotation (W : Set DiagonalPoint) :
    diagonalArea (sortingPlaneRotation '' W) = diagonalArea W := by
  rw [diagonalArea_eq_volume_image,diagonalArea_eq_volume_image]
  congr 1
  have he : diagonalEuclideanEquiv '' (sortingPlaneRotation '' W) =
      canonicalEuclideanRotation '' (diagonalEuclideanEquiv '' W) := by
    simp only [Set.image_image]
    congr 1
    funext x
    change diagonalEuclideanEquiv (sortingPlaneRotation x) =
      diagonalEuclideanEquiv (sortingPlaneRotation (diagonalEuclideanEquiv.symm (diagonalEuclideanEquiv x)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [he]
  calc
    _ = (volume.map canonicalEuclideanRotation.toHomeomorph)
        (canonicalEuclideanRotation '' (diagonalEuclideanEquiv '' W)) := by
      have hm : volume.map canonicalEuclideanRotation.toHomeomorph = volume :=
        canonicalEuclideanRotation.measurePreserving.map_eq
      rw [hm]
    _ = _ := by
      rw [canonicalEuclideanRotation.toHomeomorph.measurableEmbedding.map_apply]
      exact congrArg volume (Set.preimage_image_eq _ canonicalEuclideanRotation.injective)

/-- The whole union of radius-r balls rotates with its centers. -/
theorem canonicalRotation_ballUnion (C : Set DiagonalPoint) (r : ℝ) :
    sortingPlaneRotation '' triangularBallUnion C r =
      triangularBallUnion (sortingPlaneRotation '' C) r := by
  have hs : Function.Surjective sortingPlaneRotation :=
    fun x => ⟨sortingPlaneRotation (sortingPlaneRotation x),sortingPlaneRotation_cube x⟩
  ext x
  obtain ⟨y,rfl⟩ := hs x
  simp only [Set.mem_image,triangularBallUnion,Set.mem_iUnion,triangularBall,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨z,⟨c,hc,hz⟩,hzy⟩
    have hzy' := sortingPlaneRotation_injective hzy
    subst z
    exact ⟨sortingPlaneRotation c,⟨c,hc,rfl⟩,by
      rwa [triangularDistanceSq_sortingRotation]⟩
  · rintro ⟨_,⟨c,hc,rfl⟩,hy⟩
    exact ⟨y,⟨c,hc,by rwa [triangularDistanceSq_sortingRotation] at hy⟩,rfl⟩

/-- Rotation transports the core and remainder with exactly the same
error and radius, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalIsFat_sortingRotation {W : Set DiagonalPoint}
    {ε r : {x : ℝ // 0 < x}} (h : IsFat W ε r) :
    IsFat (sortingPlaneRotation '' W) ε r := by
  obtain ⟨A,B,hW,⟨C,hC⟩,harea⟩ := h
  refine ⟨sortingPlaneRotation '' A,sortingPlaneRotation '' B,?_,?_,?_⟩
  · rw [hW,image_union]
  · exact ⟨sortingPlaneRotation '' C,by rw [hC,canonicalRotation_ballUnion]⟩
  · simpa only [canonicalArea_sortingRotation] using harea

end
end TiltedIsing.Impl.RG
