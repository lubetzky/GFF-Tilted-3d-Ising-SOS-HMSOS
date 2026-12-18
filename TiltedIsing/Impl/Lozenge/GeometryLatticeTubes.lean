-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryLatticePattern

/-!
# Euclidean tubes under lattice translation

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: the straight-row ball cores and their tiling closures
commute with the projected lattice displacement.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
attribute [local instance] Classical.propDecidable

theorem lozengeRegion_translate_mem (t : HexCoord) (e : HexVertex × HexVertex)
    (x : DiagonalPoint) :
    x + realHex t ∈ lozengeRegion (translatedEdge t e) ↔ x ∈ lozengeRegion e := by
  simp only [lozengeRegion, Set.mem_union, translatedEdge,
    mem_triangleRegion_translate]

theorem lozengeCenter_translate (t : HexCoord) (e : HexVertex × HexVertex) :
    lozengeCenter (translatedEdge t e) = lozengeCenter e + realHex t := by
  rcases e with ⟨⟨⟨a,b⟩,c⟩,⟨⟨d,f⟩,g⟩⟩
  ext <;> simp [lozengeCenter, triangleCenter, latticePoint, translatedEdge,
    translateHex, realHex, Prod.add_def] <;> ring

theorem triangularBall_translate_mem (t : HexCoord) (x c : DiagonalPoint) (R : ℝ) :
    x + realHex t ∈ triangularBall (c + realHex t) R ↔ x ∈ triangularBall c R := by
  simp [triangularBall, triangularDistanceSq, Prod.add_def]

theorem rowBallUnion_translate_mem (t : HexCoord) (J : StraightRow) (R : ℝ)
    (x : DiagonalPoint) :
    x + realHex t ∈ rowBallUnion (translatedRow t J) R ↔ x ∈ rowBallUnion J R := by
  simp only [rowBallUnion, triangularBallUnion, translatedRow_tiles,
    translatedPattern, Equiv.finsetCongr_apply, Finset.map_eq_image,
    Finset.coe_image, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨e,he,rfl⟩, rfl⟩, hx⟩
    change x + realHex t ∈ triangularBall (lozengeCenter (translatedEdge t e)) R at hx
    rw [lozengeCenter_translate] at hx
    exact ⟨lozengeCenter e, ⟨e, he, rfl⟩,
      (triangularBall_translate_mem t x (lozengeCenter e) R).mp hx⟩
  · rintro ⟨_, ⟨e,he,rfl⟩,hx⟩
    refine ⟨lozengeCenter (translatedEdge t e), ⟨_, ⟨e,he,rfl⟩,rfl⟩, ?_⟩
    rw [lozengeCenter_translate]
    exact (triangularBall_translate_mem t x (lozengeCenter e) R).mpr hx

/-- Actual positive-area tube closures commute with arbitrary physical
translations, including all boundary tiles (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem straightTube_latticeShift_mem (v : TiltedIsing.Impl.Tetris.Cube)
    (φ : PlanarFootprintReference) (J : StraightRow) (R : ℝ) (e : HexVertex × HexVertex) :
    translatedEdge (-TiltedIsing.Impl.Tetris.diagProj v) e ∈
        straightTube (latticeShiftReference v φ).tiling
          (translatedRow (-TiltedIsing.Impl.Tetris.diagProj v) J) R ↔
      e ∈ straightTube φ.tiling J R := by
  let t := -TiltedIsing.Impl.Tetris.diagProj v
  rw [straightTube, straightTube, mem_tilingClosure_open_iff _ (rowBallUnion_isOpen _ _),
    mem_tilingClosure_open_iff _ (rowBallUnion_isOpen _ _), latticeShiftReference_tiling]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x,hxe,hx⟩
    refine ⟨x - realHex t, ?_, ?_⟩
    · exact (lozengeRegion_translate_mem t e _).mp (by simpa only [sub_add_cancel] using hxe)
    · exact (rowBallUnion_translate_mem t J R _).mp (by simpa only [sub_add_cancel] using hx)
  · rintro ⟨x,hxe,hx⟩
    exact ⟨x + realHex t, (lozengeRegion_translate_mem t e x).mpr hxe,
      (rowBallUnion_translate_mem t J R x).mpr hx⟩

end
end TiltedIsing.Impl.Lozenge
