-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalFatEntropy
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicArea

/-! # Fatness transfers through an injective diagonal-torus chart

§4.1.1 [`sec:canonical-extension`]. Projection sends every planar ball to the corresponding
flat ball. The exceptional area can only decrease, whereas an injectively
projected measurable total region retains its full area.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Set MeasureTheory Metric
noncomputable section

/-- A planar triangular-metric ball projects to exactly the flat torus
ball, retaining every period crossing. -/
theorem canonicalFlatProjection_ball (n Θ₁ Θ₂ : ℕ+) (c : DiagonalPoint) (r : ℝ) :
    flatTorusProjection n Θ₁ Θ₂ '' triangularBall c r =
      flatTorusBall n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ c) r := by
  have hb : diagonalEuclideanEquiv '' triangularBall c r = ball (diagonalEuclideanEquiv c) r := by
    rw [← diagonalEuclidean_preimage_ball]
    exact image_preimage_eq _ diagonalEuclidean_surjective
  rw [flatTorusProjection_image_eq_region,hb,← flatTorusBall_eq_orthonormalRegion,
    orthonormalTorusProjection_diagonalEuclidean]

/-- Projection preserves arbitrary unions of equal-radius balls. -/
theorem canonicalFlatProjection_ballUnion (n Θ₁ Θ₂ : ℕ+) (C : Set DiagonalPoint) (r : ℝ) :
    flatTorusProjection n Θ₁ Θ₂ '' triangularBallUnion C r =
      flatTorusBallUnion n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ '' C) r := by
  ext x
  constructor
  · rintro ⟨y,⟨c,hc,hy⟩,rfl⟩
    apply mem_iUnion₂.mpr
    refine ⟨flatTorusProjection n Θ₁ Θ₂ c,⟨c,hc,rfl⟩,?_⟩
    rw [← canonicalFlatProjection_ball]
    exact ⟨y,hy,rfl⟩
  · intro hx
    obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨p,hp,rfl⟩ := hc
    rw [← canonicalFlatProjection_ball] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,⟨p,hp,hy⟩,rfl⟩

/-- General fatness transfer through an injective measurable chart.
The geometric chart premises are separate proof ingredients, rather
than premises added to the canonical-completion source statement. -/
theorem isFatTorus_projection_of_injective (n Θ₁ Θ₂ : ℕ+)
    (W : Set DiagonalPoint) (ε r : {x : ℝ // 0 < x})
    (hW : MeasurableSet W) (hinj : Set.InjOn (flatTorusProjection n Θ₁ Θ₂) W)
    (hfat : IsFat W ε r) :
    IsFatTorus n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ '' W) ε r := by
  obtain ⟨A,B,hAB,⟨C,hC⟩,harea⟩ := hfat
  refine ⟨flatTorusProjection n Θ₁ Θ₂ '' A,flatTorusProjection n Θ₁ Θ₂ '' B,?_,?_,?_⟩
  · rw [hAB,image_union]
  · exact ⟨flatTorusProjection n Θ₁ Θ₂ '' C,by rw [hC,canonicalFlatProjection_ballUnion]⟩
  · rw [flatTorusArea_projection_eq n Θ₁ Θ₂ W hW hinj]
    exact (flatTorusArea_projection_le n Θ₁ Θ₂ B).trans harea

end
end TiltedIsing.Impl.RG
