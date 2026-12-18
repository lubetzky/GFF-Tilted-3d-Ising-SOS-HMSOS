-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessGeometry
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicRegions
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure

/-! # Translation of periodic covered support regions -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance diameterTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Translating a covered support point gives a point in the translated support region. -/
theorem interfaceCoveredSupport_translate_mem {n a b : ℕ+}
    (t : HexCoord) (V : Finset (QuotientHexVertex (diagonalLattice n a b)))
    {x : FlatDiagonalTorus n a b} (hx : x ∈ periodicCoveredSupportRegion n a b V) :
    x + flatTorusProjection n a b (realHex t) ∈ periodicCoveredSupportRegion n a b
      (V.image (sosQuotientTriangleTranslate (diagonalLattice n a b) t)) := by
  obtain ⟨z, hz, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
  apply Set.mem_iUnion₂.mpr
  refine ⟨translateHex t z, ?_, y + realHex t, (mem_triangleRegion_translate t z y).mpr hy, ?_⟩
  · rw [← sosQuotientTriangleTranslate_project]
    exact Finset.mem_image.mpr ⟨_, hz, rfl⟩
  · change QuotientAddGroup.mk (y + realHex t) = _
    simp [flatTorusProjection]

/-- The covered support region is carried exactly by torus translation. -/
theorem interfaceCoveredSupport_translate {n a b : ℕ+}
    (t : HexCoord) (V : Finset (QuotientHexVertex (diagonalLattice n a b))) :
    periodicCoveredSupportRegion n a b (V.image (sosQuotientTriangleTranslate (diagonalLattice n a b) t)) =
      (fun x => x + flatTorusProjection n a b (realHex t)) '' periodicCoveredSupportRegion n a b V := by
  classical
  have hc (q : QuotientHexVertex (diagonalLattice n a b)) :
      sosQuotientTriangleTranslate (diagonalLattice n a b) (-t)
        (sosQuotientTriangleTranslate (diagonalLattice n a b) t q) = q := by
    rcases q with ⟨q, b⟩
    simp [sosQuotientTriangleTranslate, QuotientAddGroup.mk_neg]
  have hV : (V.image (sosQuotientTriangleTranslate (diagonalLattice n a b) t)).image
      (sosQuotientTriangleTranslate (diagonalLattice n a b) (-t)) = V := by
    ext q
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, he⟩
      have hrq : r = q := (hc r).symm.trans he
      simpa only [hrq] using hr
    · intro hq
      exact ⟨_, ⟨q, hq, rfl⟩, hc q⟩
  have hneg : flatTorusProjection n a b (realHex (-t)) =
      -flatTorusProjection n a b (realHex t) := by
    have hr : realHex (-t) = -realHex t := by ext <;> simp [realHex]
    rw [hr]
    simp [flatTorusProjection]
  ext x
  constructor
  · intro hx
    have hh := interfaceCoveredSupport_translate_mem (-t)
      (V.image (sosQuotientTriangleTranslate (diagonalLattice n a b) t)) hx
    rw [hV, hneg] at hh
    exact ⟨_, hh, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    exact interfaceCoveredSupport_translate_mem t V hy

/-- The diameter of a covered periodic support is invariant under translation. -/
theorem interfaceCoveredDiameter_translate {n a b : ℕ+}
    (t : HexCoord) (V : Finset (QuotientHexVertex (diagonalLattice n a b))) :
    periodicCoveredDiameter n a b (V.image (sosQuotientTriangleTranslate (diagonalLattice n a b) t)) =
      periodicCoveredDiameter n a b V := by
  rw [periodicCoveredDiameter, interfaceCoveredSupport_translate, periodicCoveredDiameter]
  let offset := orthonormalTorusEquiv n a b (flatTorusProjection n a b (realHex t))
  have himage : orthonormalTorusEquiv n a b ''
      ((fun x => x + flatTorusProjection n a b (realHex t)) '' periodicCoveredSupportRegion n a b V) =
      (fun x => x + offset) '' (orthonormalTorusEquiv n a b '' periodicCoveredSupportRegion n a b V) := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, (map_add (orthonormalTorusEquiv n a b) y _).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, map_add (orthonormalTorusEquiv n a b) y _⟩
  rw [himage]
  have hiso : Isometry (fun x => x + offset) := Isometry.of_dist_eq (by
    intro x y
    exact dist_add_right x y offset)
  exact hiso.diam_image _

/-- The covered diameter of a finite tile pattern is invariant under tile translation. -/
theorem interfaceWitnessCoveredDiameter_translate {n a b : ℕ+}
    (t : HexCoord) (W : Finset (PeriodicTile n a b)) :
    periodicCoveredDiameter n a b
      (periodicPatternSupport n a b (periodicTileFinsetShift n a b t W)) =
      periodicCoveredDiameter n a b (periodicPatternSupport n a b W) := by
  rw [interfaceWitnessSupport_finsetShift]
  simpa [quotientHexShift, sosQuotientTriangleTranslate, Finset.map_eq_image] using
    interfaceCoveredDiameter_translate t (periodicPatternSupport n a b W)

end
end TiltedIsing.Impl.Transfer
