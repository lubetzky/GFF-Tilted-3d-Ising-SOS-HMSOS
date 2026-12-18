-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessNumerics
public import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBoundsSixClassTranslation

/-! # Fields of the translated six-class presentation -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- Translation carries the tile field of a six-class presentation. -/
theorem interfaceTranslatedPresentation_tiles
    {n a b : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n a b)}
    (p : PeriodicSixUnionPresentation n a b R δ κ s root) (t : HexCoord) :
    (hmsosRgSixClassTranslatePresentation p t).tiles =
      p.tiles.image (Sym2.map (canonicalVertexTranslation n a b t)) := by
  change periodicTilePattern n a b (canonicalPatternTranslation t (p.physicalSubpattern p.tiles)) = _
  rw [hmsosRgSixClass_periodicTilePattern_translate,
    p.physicalSubpattern_pattern p.tiles (Finset.Subset.refl _)]

/-- Translation carries each class field of a six-class presentation. -/
theorem interfaceTranslatedPresentation_classes
    {n a b : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n a b)}
    (p : PeriodicSixUnionPresentation n a b R δ κ s root) (t : HexCoord) (i : Fin 6) :
    (hmsosRgSixClassTranslatePresentation p t).classes i =
      (p.classes i).image (Sym2.map (canonicalVertexTranslation n a b t)) := by
  change periodicTilePattern n a b (canonicalPatternTranslation t (p.physicalSubpattern (p.classes i))) = _
  rw [hmsosRgSixClass_periodicTilePattern_translate,
    p.physicalSubpattern_pattern (p.classes i) (p.subsets.1 i)]

/-- Translation carries the remainder field of a six-class presentation. -/
theorem interfaceTranslatedPresentation_remainder
    {n a b : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n a b)}
    (p : PeriodicSixUnionPresentation n a b R δ κ s root) (t : HexCoord) :
    (hmsosRgSixClassTranslatePresentation p t).remainder =
      p.remainder.image (Sym2.map (canonicalVertexTranslation n a b t)) := by
  change periodicTilePattern n a b (canonicalPatternTranslation t (p.physicalSubpattern p.remainder)) = _
  rw [hmsosRgSixClass_periodicTilePattern_translate,
    p.physicalSubpattern_pattern p.remainder p.subsets.2]

/-- Translation carries the planar tiling field of a six-class presentation. -/
theorem interfaceTranslatedPresentation_tiling
    {n a b : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n a b)}
    (p : PeriodicSixUnionPresentation n a b R δ κ s root) (t : HexCoord) :
    (hmsosRgSixClassTranslatePresentation p t).tiling =
      translatedEdge (sortingTranslation t) '' p.tiling := rfl

/-- The planar tiling of a shifted surface is the translated original tiling. -/
theorem interfaceShiftedSurface_tiling_eq_image
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b}
    (hφ : IsMonotoneSurface φ.1) (v : Cube) :
    surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 =
      translatedEdge (-diagProj v) '' surfacePlaquetteImage φ.1 := by
  ext e
  obtain ⟨p, rfl⟩ := (edgeTranslationEquiv (-diagProj v)).surjective e
  change translatedEdge (-diagProj v) p ∈ surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ↔
    translatedEdge (-diagProj v) p ∈ translatedEdge (-diagProj v) '' surfacePlaquetteImage φ.1
  have ht : translatedEdge (-diagProj v) p ∈ surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ↔
      p ∈ surfacePlaquetteImage φ.1 := latticeShiftReference_tiling v (planarHistory_reference φ hφ) p
  exact ht.trans (edgeTranslationEquiv (-diagProj v)).injective.mem_set_image.symm

end
end TiltedIsing.Impl.Transfer
