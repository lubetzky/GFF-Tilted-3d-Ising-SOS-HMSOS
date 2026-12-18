-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslatePresentation

/-! # Translation of rooted family witness presentations -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance rootedPresentationsTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

private theorem presentation_cast_tiles {n a b : ℕ+} {R δ κ : ℝ} {s s' : ℕ}
    {r r' : QuotientHexVertex (diagonalLattice n a b)} (hc : s = s') (hr : r = r')
    (p : PeriodicSixUnionPresentation n a b R δ κ s r) :
    (hr ▸ hc ▸ p).tiles = p.tiles := by
  cases hc
  cases hr
  rfl

private theorem presentation_cast_tiling {n a b : ℕ+} {R δ κ : ℝ} {s s' : ℕ}
    {r r' : QuotientHexVertex (diagonalLattice n a b)} (hc : s = s') (hr : r = r')
    (p : PeriodicSixUnionPresentation n a b R δ κ s r) :
    (hr ▸ hc ▸ p).tiling = p.tiling := by
  cases hc
  cases hr
  rfl

private theorem presentation_cast_remainder {n a b : ℕ+} {R δ κ : ℝ} {s s' : ℕ}
    {r r' : QuotientHexVertex (diagonalLattice n a b)} (hc : s = s') (hr : r = r')
    (p : PeriodicSixUnionPresentation n a b R δ κ s r) :
    (hr ▸ hc ▸ p).remainder = p.remainder := by
  cases hc
  cases hr
  rfl

private theorem presentation_cast_classes {n a b : ℕ+} {R δ κ : ℝ} {s s' : ℕ}
    {r r' : QuotientHexVertex (diagonalLattice n a b)} (hc : s = s') (hr : r = r')
    (p : PeriodicSixUnionPresentation n a b R δ κ s r) (i : Fin 6) :
    (hr ▸ hc ▸ p).classes i = p.classes i := by
  cases hc
  cases hr
  rfl

/-- Rooted six-class presentations transport with the family and the witness. -/
theorem interfaceFamilyWitnessClasses_translate_of_classes
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (W : Finset (PeriodicTile n a b)) (C R L D : ℝ) (hL : 1 ≤ L)
    (hclasses : ∀ root ∈ periodicPatternSupport n a b W,
      ∃ p : PeriodicSixUnionPresentation n a b R (C * L / D) (C * R ^ 2 / L) W.card root,
        p.tiles = periodicTilePattern n a b W ∧ p.tiling = surfacePlaquetteImage φ.1 ∧
        p.remainder = periodicTilePattern n a b (periodicRowRemainder n a b (familyTiles B)
          (fun i : ↥(familyPieces B) => i.1) L) ∧
        ∀ i, p.classes i = periodicTilePattern n a b
          (projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1)
            (retainedRow (fun i : ↥(familyPieces B) => i.1) L) (sixTubeClassPair i) R)) :
    ∀ root ∈ periodicPatternSupport n a b (periodicTileFinsetShift n a b (diagProj u) W),
      ∃ p : PeriodicSixUnionPresentation n a b R (C * L / D) (C * R ^ 2 / L)
          (periodicTileFinsetShift n a b (diagProj u) W).card root,
        p.tiles = periodicTilePattern n a b (periodicTileFinsetShift n a b (diagProj u) W) ∧
        p.tiling = surfacePlaquetteImage φ'.1 ∧
        p.remainder = periodicTilePattern n a b (periodicRowRemainder n a b
          (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
          (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
            interfaceAtomTr_injective u h⟩)) => i.1) L) ∧
        ∀ i, p.classes i = periodicTilePattern n a b
          (projectedTubeClassTiles n a b (surfacePlaquetteImage φ'.1)
            (retainedRow (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
              interfaceAtomTr_injective u h⟩)) => i.1) L) (sixTubeClassPair i) R) := by
  classical
  let z := diagProj u
  let t : HexCoord := (z.2 - z.1, -z.1)
  have ht : sortingTranslation t = z := by
    dsimp [t, sortingTranslation]
    ext <;> simp <;> ring
  have hv : canonicalVertexTranslation n a b t = quotientHexShift (diagonalLattice n a b) z := by
    funext x
    simp [canonicalVertexTranslation, quotientHexShift, ht]
  have hs : φ' = sosLocalitySurfaceShift (-u) φ := by
    apply Subtype.ext
    rw [h]
    funext c
    simp [physicalInterfaceCubeTranslate, sosLocalitySurfaceShift, sosLocalitySpinShift, sub_eq_add_neg]
  have hz : -diagProj (-u) = z := by
    rcases u with ⟨x, y, w⟩
    ext <;> simp [z, diagProj] <;> ring
  intro root hroot
  rw [interfaceWitnessSupport_finsetShift] at hroot
  obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hroot
  obtain ⟨P, htiles, htiling, hrem, hcls⟩ := hclasses r hr
  have hrootEq : canonicalVertexTranslation n a b t r = quotientHexShift (diagonalLattice n a b) z r :=
    congrFun hv r
  have hcard : W.card = (periodicTileFinsetShift n a b z W).card := (Finset.card_map _).symm
  change ∃ p : PeriodicSixUnionPresentation n a b R (C * L / D) (C * R ^ 2 / L)
      (periodicTileFinsetShift n a b z W).card (quotientHexShift (diagonalLattice n a b) z r), _
  let P' : PeriodicSixUnionPresentation n a b R (C * L / D) (C * R ^ 2 / L)
      (periodicTileFinsetShift n a b z W).card (quotientHexShift (diagonalLattice n a b) z r) :=
    hrootEq ▸ hcard ▸ hmsosRgSixClassTranslatePresentation P t
  refine ⟨P', ?_, ?_, ?_, ?_⟩
  · dsimp only [P']
    rw [presentation_cast_tiles, interfaceTranslatedPresentation_tiles, htiles]
    change _ = periodicTilePattern n a b (W.map (periodicTileShift n a b z).toEmbedding)
    rw [periodicTilePattern_shift, hv]
  · dsimp only [P']
    rw [presentation_cast_tiling, interfaceTranslatedPresentation_tiling, htiling, hs,
      interfaceShiftedSurface_tiling_eq_image hφ (-u), hz, ht]
  · dsimp only [P']
    rw [presentation_cast_remainder, interfaceTranslatedPresentation_remainder, hrem,
      interfaceFamilyRowRemainder_translate_of_one_le (hφ' := hφ') u h B L hL]
    have he (S : Finset (PeriodicTile n a b)) :
        S.image (periodicTileShift n a b z) = S.map (periodicTileShift n a b z).toEmbedding := by
      ext x
      simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
    rw [he, periodicTilePattern_shift, hv]
  · intro i
    dsimp only [P']
    rw [presentation_cast_classes, interfaceTranslatedPresentation_classes, hcls i,
      interfaceFamilyWitnessClass_translate_of_one_le u h B L R hL (sixTubeClassPair i)]
    change _ = periodicTilePattern n a b (Finset.map (periodicTileShift n a b z).toEmbedding _)
    rw [periodicTilePattern_shift, hv]

end
end TiltedIsing.Impl.Transfer
