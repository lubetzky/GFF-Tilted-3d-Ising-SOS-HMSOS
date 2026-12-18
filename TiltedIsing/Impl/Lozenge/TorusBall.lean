-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusMeasure

/-!
# Flat balls in the orthonormal cover

These are the balls of the proof of Lemma 3.9 [`lem:periodic-unions`], on the continuous quotient, including balls crossing a period-cell boundary.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory

/-- Projection to the flat torus from its orthonormal covering chart. -/
noncomputable def orthonormalTorusProjection (n Θ₁ Θ₂ : ℕ+) (x : GeometryPlane) :
    FlatDiagonalTorus n Θ₁ Θ₂ :=
  (orthonormalTorusEquiv n Θ₁ Θ₂).symm (QuotientAddGroup.mk x)

@[simp] theorem orthonormalTorusProjection_diagonalEuclidean (n Θ₁ Θ₂ : ℕ+)
    (p : DiagonalPoint) :
    orthonormalTorusProjection n Θ₁ Θ₂ (diagonalEuclideanEquiv p) =
      flatTorusProjection n Θ₁ Θ₂ p := by
  apply (orthonormalTorusEquiv n Θ₁ Θ₂).injective
  simp [orthonormalTorusProjection]

/-- Region projection is the ordinary image under the orthonormal quotient map. -/
theorem orthonormalTorusRegion_eq_image (n Θ₁ Θ₂ : ℕ+) (A : Set GeometryPlane) :
    orthonormalTorusRegion n Θ₁ Θ₂ A = orthonormalTorusProjection n Θ₁ Θ₂ '' A := by
  rw [orthonormalTorusRegion,Set.image_image]
  rfl

/-- The diagonal distance is Euclidean distance in the orthonormal chart. -/
theorem periodDistance_eq_orthonormal_dist (p q : DiagonalPoint) :
    periodDistance true p q = dist (diagonalEuclideanEquiv p) (diagonalEuclideanEquiv q) := by
  simp only [periodDistance, ite_true, diagonalEuclideanEquiv_apply,
    ← diagonalEuclidean_dist_sq, Real.sqrt_sq dist_nonneg]

/-- A flat torus ball is the projection of a covering-plane ball, with every
period crossing retained. -/
theorem flatTorusBall_eq_orthonormalRegion (n Θ₁ Θ₂ : ℕ+) (c : GeometryPlane) (R : ℝ) :
    flatTorusBall n Θ₁ Θ₂ (orthonormalTorusProjection n Θ₁ Θ₂ c) R =
      orthonormalTorusRegion n Θ₁ Θ₂ (ball c R) := by
  rw [orthonormalTorusRegion_eq_image]
  ext z
  constructor
  · rintro ⟨p,q,hp,hq,hpq⟩
    let y := diagonalEuclideanEquiv p-diagonalEuclideanEquiv q+c
    have hdist : dist y c = periodDistance true p q := by
      rw [periodDistance_eq_orthonormal_dist,dist_eq_norm,dist_eq_norm]
      congr 1
      dsimp [y]
      abel
    refine ⟨y,by simpa only [Metric.mem_ball,hdist] using hpq,?_⟩
    have heq : (QuotientAddGroup.mk (diagonalEuclideanEquiv q) :
        GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂) = QuotientAddGroup.mk c := by
      have h := congrArg (orthonormalTorusEquiv n Θ₁ Θ₂) hq
      simpa only [orthonormalTorusEquiv_projection,orthonormalTorusProjection,
        AddEquiv.apply_symm_apply] using h
    have hy : orthonormalTorusProjection n Θ₁ Θ₂ y =
        orthonormalTorusProjection n Θ₁ Θ₂ (diagonalEuclideanEquiv p) := by
      unfold orthonormalTorusProjection
      congr 1
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have he : y-diagonalEuclideanEquiv p = -(diagonalEuclideanEquiv q-c) := by
        dsimp [y]; abel
      rw [he]
      exact (orthonormalPeriodLattice n Θ₁ Θ₂).neg_mem
        (QuotientAddGroup.eq_iff_sub_mem.mp heq)
    simpa only [orthonormalTorusProjection_diagonalEuclidean,hp] using hy
  · rintro ⟨y,hy,rfl⟩
    refine ⟨diagonalEuclideanEquiv.symm y,diagonalEuclideanEquiv.symm c,?_,?_,?_⟩
    · simpa using (orthonormalTorusProjection_diagonalEuclidean n Θ₁ Θ₂
        (diagonalEuclideanEquiv.symm y)).symm
    · simpa using (orthonormalTorusProjection_diagonalEuclidean n Θ₁ Θ₂
        (diagonalEuclideanEquiv.symm c)).symm
    · simpa [periodDistance_eq_orthonormal_dist] using hy

/-- The projection of a union of balls is the flat ball union. -/
theorem flatTorusBallUnion_eq_orthonormalRegion (n Θ₁ Θ₂ : ℕ+)
    (s : Set GeometryPlane) (R : ℝ) :
    flatTorusBallUnion n Θ₁ Θ₂ (orthonormalTorusProjection n Θ₁ Θ₂ '' s) R =
      orthonormalTorusRegion n Θ₁ Θ₂ (ballUnion s R) := by
  rw [orthonormalTorusRegion_eq_image]
  ext z
  constructor
  · intro hz
    obtain ⟨q,⟨c,hc,rfl⟩,hz⟩ := Set.mem_iUnion₂.mp hz
    rw [flatTorusBall_eq_orthonormalRegion,orthonormalTorusRegion_eq_image] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨y,Set.mem_iUnion₂.mpr ⟨c,hc,hy⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨c,hc,hy⟩ := Set.mem_iUnion₂.mp hy
    apply Set.mem_iUnion₂.mpr
    refine ⟨orthonormalTorusProjection n Θ₁ Θ₂ c,⟨c,hc,rfl⟩,?_⟩
    rw [flatTorusBall_eq_orthonormalRegion,orthonormalTorusRegion_eq_image]
    exact ⟨y,hy,rfl⟩

end TiltedIsing.Impl.Lozenge

end
