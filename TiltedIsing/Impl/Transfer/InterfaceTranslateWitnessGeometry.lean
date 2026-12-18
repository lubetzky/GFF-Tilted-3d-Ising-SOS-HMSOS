-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessBudget
public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicHistoryReadoutShift

/-! # Translation of the support of a periodic witness -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section
variable {n a b : ℕ+}

/-- Translation commutes with the three quotient neighbours. -/
theorem interfaceWitnessTriangleTranslate_neighbor (u : HexCoord)
    (x : QuotientHexVertex (diagonalLattice n a b)) (i : Fin 3) :
    sosQuotientTriangleTranslate (diagonalLattice n a b) u (quotientNeighbor _ x i) =
      quotientNeighbor _ (sosQuotientTriangleTranslate (diagonalLattice n a b) u x) i := by
  obtain ⟨y, rfl⟩ := quotientHex_surjective (diagonalLattice n a b) x
  rw [quotientNeighbor_mk, sosQuotientTriangleTranslate_project,
    sosQuotientTriangleTranslate_project, quotientNeighbor_mk, lozengeNeighbor_translate]

/-- The vertices supporting a periodic tile family translate with the tiles. -/
theorem interfaceWitnessSupport_translate (u : HexCoord) (P : Finset (PeriodicTile n a b)) :
    periodicPatternSupport n a b (P.image (sosPeriodicTileTranslate n a b u)) =
      (periodicPatternSupport n a b P).image
        (sosQuotientTriangleTranslate (diagonalLattice n a b) u) := by
  let e := sosQuotientTriangleTranslate (diagonalLattice n a b) u
  let f := sosPeriodicTileTranslate n a b u
  ext x
  simp only [periodicPatternSupport, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
    change (x = e p.1 ∨ x = quotientNeighbor _ (e p.1) p.2) at hx
    rw [← interfaceWitnessTriangleTranslate_neighbor] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, ⟨p, hp, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨p, hp, Or.inr rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl | rfl⟩, rfl⟩
    · exact ⟨f p, ⟨p, hp, rfl⟩, Or.inl rfl⟩
    · exact ⟨f p, ⟨p, hp, rfl⟩, Or.inr (interfaceWitnessTriangleTranslate_neighbor u p.1 p.2)⟩

/-- The interface tile shift transports the supporting quotient triangles. -/
theorem interfaceWitnessSupport_finsetShift (u : HexCoord) (P : Finset (PeriodicTile n a b)) :
    periodicPatternSupport n a b (periodicTileFinsetShift n a b u P) =
      (periodicPatternSupport n a b P).map
        (quotientHexShift (diagonalLattice n a b) u).toEmbedding := by
  simpa [periodicTileFinsetShift, periodicTileShift, quotientHexShift,
    sosPeriodicTileTranslate, sosQuotientTriangleTranslate, Finset.map_eq_image] using
    interfaceWitnessSupport_translate u P

/-- Membership in the projected reference tiling is preserved by the lattice shift. -/
theorem interfaceWitnessInTiling_translate
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (v : Cube) (W : Finset (PeriodicTile n a b)) :
    ((W.image (sosPeriodicTileTranslate n a b (-diagProj v)) :
        Finset (PeriodicTile n a b)) : Set _) ⊆
      projectPeriodicTile n a b '' surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ↔
    (W : Set _) ⊆ projectPeriodicTile n a b '' surfacePlaquetteImage φ.1 := by
  let t := sosPeriodicTileTranslate n a b (-diagProj v)
  have hm (p : HexVertex × HexVertex) :
      translatedEdge (-diagProj v) p ∈ surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ↔
        p ∈ surfacePlaquetteImage φ.1 :=
    latticeShiftReference_tiling v (planarHistory_reference φ hφ) p
  have hq (q : PeriodicTile n a b) :
      t q ∈ projectPeriodicTile n a b '' surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ↔
        q ∈ projectPeriodicTile n a b '' surfacePlaquetteImage φ.1 := by
    constructor
    · rintro ⟨e, he, hproj⟩
      obtain ⟨p, rfl⟩ := (edgeTranslationEquiv (-diagProj v)).surjective e
      change projectPeriodicTile n a b (translatedEdge (-diagProj v) p) = t q at hproj
      rw [← sosPeriodicTileTranslate_project] at hproj
      exact ⟨p, (hm p).mp he, t.injective hproj⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨translatedEdge (-diagProj v) p, (hm p).mpr hp,
        (sosPeriodicTileTranslate_project n a b (-diagProj v) p).symm⟩
  constructor
  · intro h q hqW
    exact (hq q).mp (h (Finset.mem_image.mpr ⟨q, hqW, rfl⟩))
  · intro h q hqW
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqW
    exact (hq p).mpr (h hp)

end
end TiltedIsing.Impl.Transfer
