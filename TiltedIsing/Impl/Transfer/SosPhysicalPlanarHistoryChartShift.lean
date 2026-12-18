-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryFinitePatch
import TiltedIsing.Impl.Sos.PlanarHistoryTranslationTiles
import TiltedIsing.Impl.Lozenge.GeometryLatticePattern

/-! # Translation of the actual radius cutoff in a planar SOS chart -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem periodDistance_add_right (x y d : DiagonalPoint) :
    periodDistance true (x+d) (y+d) = periodDistance true x y := by
  rw [periodDistance_eq_orthonormal_dist, periodDistance_eq_orthonormal_dist,
    map_add, map_add, dist_add_right]

private theorem triangleCutoff_translate (u : HexCoord) (t : HexVertex)
    (o : DiagonalPoint) (r : ℝ) :
    (∀ x ∈ triangleRegion (translateHex u t), periodDistance true x (o + realHex u) < r) ↔
      ∀ x ∈ triangleRegion t, periodDistance true x o < r := by
  constructor
  · intro h x hx
    simpa only [periodDistance_add_right] using
      h (x + realHex u) ((mem_triangleRegion_translate u t x).mpr hx)
  · intro h x hx
    let y := x - realHex u
    have he : y + realHex u = x := sub_add_cancel _ _
    have hy := (mem_triangleRegion_translate u t y).mp (he ▸ hx)
    rw [← he, periodDistance_add_right]
    exact h y hy

/-- Two embedded charts at the same radius over shifted references
contain exactly the translated tiles, regardless of the embedding boxes. -/
theorem sosPhysicalRadiusHistoryChart_tiles_shift
    {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1) (v : Cube)
    (C : SosPhysicalRadiusHistoryChart φ β r o)
    (D : SosPhysicalRadiusHistoryChart (sosLocalitySurfaceShift v φ) β r
      (o + realHex (-diagProj v))) :
    D.tiles = C.tiles.image (planarHistory_tileShift v) := by
  rw [C.tiles_eq_planarFilter hφ,
    D.tiles_eq_planarFilter (sosLocalitySurfaceShift_monotone v φ hφ)]
  ext q
  obtain ⟨e, rfl⟩ := (planarHistory_tileShift v).surjective q
  rw [Finset.mem_filter, Finset.mem_image]
  have he :
      (∃ p ∈ (sosPlanarRadiusTiles o r).filter (fun e => e ∈ surfacePlaquetteImage φ.1),
        planarHistory_tileShift v p = planarHistory_tileShift v e) ↔
        e ∈ (sosPlanarRadiusTiles o r).filter (fun e => e ∈ surfacePlaquetteImage φ.1) := by
    simp only [(planarHistory_tileShift v).injective.eq_iff, exists_eq_right]
  rw [he, Finset.mem_filter, mem_sosPlanarRadiusTiles, mem_sosPlanarRadiusTiles]
  change
    ((∀ x ∈ triangleRegion (translateHex (-diagProj v) e.1),
        periodDistance true x (o + realHex (-diagProj v)) < r) ∧
      (∀ x ∈ triangleRegion (translateHex (-diagProj v) e.2),
        periodDistance true x (o + realHex (-diagProj v)) < r)) ∧
      translatedEdge (-diagProj v) e ∈
        (latticeShiftReference v (planarHistory_reference φ hφ)).tiling ↔ _
  rw [triangleCutoff_translate, triangleCutoff_translate, latticeShiftReference_tiling]
  rfl

/-- A chart of larger radius contains the smaller chart whenever the
radius difference covers the distance between the two centers. -/
theorem sosPhysicalRadiusHistoryChart_tiles_subset_of_centerDistance
    {n a b : ℕ+} {β r R : ℝ} {o p : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (C : SosPhysicalRadiusHistoryChart φ β r o)
    (D : SosPhysicalRadiusHistoryChart φ β R p)
    (hR : r + periodDistance true o p ≤ R) : C.tiles ⊆ D.tiles := by
  rw [C.tiles_eq_planarFilter hφ, D.tiles_eq_planarFilter hφ]
  intro e h
  simp only [Finset.mem_filter, mem_sosPlanarRadiusTiles] at h ⊢
  have hnear (x : DiagonalPoint) (hx : periodDistance true x o < r) :
      periodDistance true x p < R := by
    have htri : periodDistance true x p ≤
        periodDistance true x o + periodDistance true o p := by
      simp only [periodDistance_eq_orthonormal_dist]
      exact dist_triangle _ _ _
    linarith
  exact ⟨⟨fun x hx => hnear x (h.1.1 x hx), fun x hx => hnear x (h.1.2 x hx)⟩, h.2⟩

end
end TiltedIsing.Impl.Transfer
end
