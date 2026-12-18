-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateLowerIdentify
public import TiltedIsing.Impl.Transfer.InterfaceTranslateAtomPieces
public import TiltedIsing.Impl.Transfer.InterfaceTranslateExtraPieces
public import TiltedIsing.Impl.Transfer.InterfaceTranslateRowsRelations
public import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBoundsSixClassTranslation

/-! # Translation of atom and family covers -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Lower-cover pieces of an atom correspond after translation. -/
theorem interfaceAtomLowerPieces_forward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ)
    {p : StackCoverPiece} (hp : p ∈ atomLowerPieces G) :
    ∃ q ∈ atomLowerPieces (interfaceAtomTr (hφ0' := hφ') u h G),
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  obtain ⟨C, _, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨q, hq, he⟩ := interfaceTranslateLowerPieces_forward G.history.lower C (-u) hp
  refine ⟨q, ?_, ?_⟩
  · unfold atomLowerPieces
    have hh := interfaceTranslateTwoStep_heq_sosShift (hφ' := hφ') u h G.history.lower
    have hs : φ' = sosLocalitySurfaceShift (-u) φ := by
      apply Subtype.ext
      rw [h]
      funext c
      simp [physicalInterfaceCubeTranslate, sosLocalitySurfaceShift, sosLocalitySpinShift, sub_eq_add_neg]
    cases hs
    have hh' := eq_of_heq hh
    rw [interfaceAtomTr_history, interfaceTranslateHistory_lower, hh']
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hq⟩
  · rw [interfacePeriodicTileShift_eq_sos]
    exact he

/-- Every translated lower-cover piece has an original counterpart. -/
theorem interfaceAtomLowerPieces_backward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ)
    {q : StackCoverPiece} (hq : q ∈ atomLowerPieces (interfaceAtomTr (hφ0' := hφ') u h G)) :
    ∃ p ∈ atomLowerPieces G,
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  have hh := interfaceTranslateTwoStep_heq_sosShift (hφ' := hφ') u h G.history.lower
  have hs : φ' = sosLocalitySurfaceShift (-u) φ := by
    apply Subtype.ext
    rw [h]
    funext c
    simp [physicalInterfaceCubeTranslate, sosLocalitySurfaceShift, sosLocalitySpinShift, sub_eq_add_neg]
  cases hs
  have hh' := eq_of_heq hh
  unfold atomLowerPieces at hq
  rw [interfaceAtomTr_history, interfaceTranslateHistory_lower, hh'] at hq
  obtain ⟨C', _, hq⟩ := Finset.mem_biUnion.mp hq
  let e := (sosLocalityHistoryShift_graphIso (-u) G.history.lower).connectedComponentEquiv
  obtain ⟨C, rfl⟩ := e.surjective C'
  obtain ⟨p, hp, he⟩ := interfaceTranslateLowerPieces_backward G.history.lower C (-u) hq
  refine ⟨p, Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, hp⟩, ?_⟩
  rw [interfacePeriodicTileShift_eq_sos]
  exact he

/-- Atom-cover pieces have translated projected counterparts. -/
theorem interfaceAtomPieces_forward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ)
    {p : StackCoverPiece} (hp : p ∈ atomPieces G) :
    ∃ q ∈ atomPieces (interfaceAtomTr (hφ0' := hφ') u h G),
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨q, hq, he⟩ := interfaceAtomLowerPieces_forward (hφ' := hφ') u h G hp
    exact ⟨q, Finset.mem_union_left _ hq, he⟩
  · obtain ⟨q, hq, he⟩ := interfaceAtomVerticalPieces_forward (hφ' := hφ') u h G hp
    exact ⟨q, Finset.mem_union_right _ hq, he⟩

/-- Translated atom-cover pieces have original projected counterparts. -/
theorem interfaceAtomPieces_backward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ)
    {q : StackCoverPiece} (hq : q ∈ atomPieces (interfaceAtomTr (hφ0' := hφ') u h G)) :
    ∃ p ∈ atomPieces G,
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨p, hp, he⟩ := interfaceAtomLowerPieces_backward u h G hq
    exact ⟨p, Finset.mem_union_left _ hp, he⟩
  · obtain ⟨p, hp, he⟩ := interfaceAtomVerticalPieces_backward u h G hq
    exact ⟨p, Finset.mem_union_right _ hp, he⟩

/-- Every family-cover piece has a translated projected counterpart. -/
theorem interfaceFamilyPieces_forward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    {p : StackCoverPiece} (hp : p ∈ familyPieces B) :
    ∃ q ∈ familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
        interfaceAtomTr_injective u h⟩),
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨G, hG, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨q, hq, he⟩ := interfaceAtomPieces_forward (hφ' := hφ') u h G hp
    exact ⟨q, Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_map.mpr ⟨G, hG, rfl⟩, hq⟩), he⟩
  · obtain ⟨q, hq, he⟩ := interfaceExtraPieces_forward (hφ' := hφ') u h B hp
    exact ⟨q, Finset.mem_union_right _ hq, he⟩

/-- Every translated family-cover piece has an original projected counterpart. -/
theorem interfaceFamilyPieces_backward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    {q : StackCoverPiece} (hq : q ∈ familyPieces (B.map
      ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩)) :
    ∃ p ∈ familyPieces B,
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨G', hG', hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨G, hG, rfl⟩ := Finset.mem_map.mp hG'
    obtain ⟨p, hp, he⟩ := interfaceAtomPieces_backward u h G hq
    exact ⟨p, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨G, hG, hp⟩), he⟩
  · obtain ⟨p, hp, he⟩ := interfaceExtraPieces_backward u h B hq
    exact ⟨p, Finset.mem_union_right _ hp, he⟩

/-- The deterministic stack enlargement of a family cover commutes with translation. -/
theorem interfaceFamilyStack_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (L R : ℝ) (hL : 1 < L) :
    periodicStackEnlargement n a b (surfacePlaquetteImage φ'.1)
      (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
      (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
        interfaceAtomTr_injective u h⟩)) => i.1) L R =
    (periodicTileShift n a b (diagProj u)) ''
      periodicStackEnlargement n a b (surfacePlaquetteImage φ.1) (familyTiles B)
        (fun i : ↥(familyPieces B) => i.1) L R := by
  have hs : φ' = sosLocalitySurfaceShift (-u) φ := by
    apply Subtype.ext
    rw [h]
    funext c
    simp [physicalInterfaceCubeTranslate, sosLocalitySurfaceShift, sosLocalitySpinShift, sub_eq_add_neg]
  have ht := interfaceTranslateStack_of_projectedExistence (φ := φ) hφ (-u)
    (familyTiles B)
    (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
    (fun i : ↥(familyPieces B) => i.1)
    (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
      interfaceAtomTr_injective u h⟩)) => i.1) L R hL
  have ht' := ht (by simpa [← interfacePeriodicTileShift_eq_sos, Finset.map_eq_image] using interfaceFamilyTiles_translate u h B)
    (by intro i J hi; exact familyPieces_rows B i.2 hi)
    (by intro i J hi; rw [← hs]; exact familyPieces_rows _ i.2 hi)
    (by intro i; obtain ⟨q, hq, he⟩ := interfaceFamilyPieces_forward (hφ' := hφ') u h B i.2
        exact ⟨⟨q, hq⟩, by simpa [← interfacePeriodicTileShift_eq_sos] using he⟩)
    (by intro i; obtain ⟨p, hp, he⟩ := interfaceFamilyPieces_backward u h B i.2
        exact ⟨⟨p, hp⟩, by simpa [← interfacePeriodicTileShift_eq_sos] using he⟩)
  simpa [← hs, ← interfacePeriodicTileShift_eq_sos] using ht'

/-- A witness construction equation is preserved by translation of its tile set. -/
theorem interfaceFamilyStackConstruction_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (L R : ℝ) (hL : 1 < L)
    (W : Finset (PeriodicTile n a b))
    (hW : (W : Set _) = periodicStackEnlargement n a b (surfacePlaquetteImage φ.1)
      (familyTiles B) (fun i : ↥(familyPieces B) => i.1) L R) :
    ((periodicTileFinsetShift n a b (diagProj u) W : Finset _) : Set _) =
      periodicStackEnlargement n a b (surfacePlaquetteImage φ'.1)
        (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
        (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
          interfaceAtomTr_injective u h⟩)) => i.1) L R := by
  rw [interfaceFamilyStack_translate u h B L R hL, ← hW]
  simp [periodicTileFinsetShift, Finset.map_eq_image]

private theorem interfacePresentation_tiles_cast
    {n a b : ℕ+} {R δ κ : ℝ} {s s' : ℕ}
    {root : QuotientHexVertex (diagonalLattice n a b)}
    (h : s = s') (p : PeriodicSixUnionPresentation n a b R δ κ s root) :
    (h ▸ p : PeriodicSixUnionPresentation n a b R δ κ s' root).tiles = p.tiles := by
  cases h
  rfl

/-- Translating the tile set preserves membership in the six-class family. -/
theorem interfaceSixClassFamily_shift
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n a b : ℕ+}
    (z : HexCoord) (W : Finset (PeriodicTile n a b))
    (hW : periodicTilePattern n a b W ∈ interfaceSixClassFamily U β n a b) :
    periodicTilePattern n a b (periodicTileFinsetShift n a b z W) ∈
      interfaceSixClassFamily U β n a b := by
  change periodicTilePattern n a b (W.map (periodicTileShift n a b z).toEmbedding) ∈ _
  rw [periodicTilePattern_shift]
  change (periodicTilePattern n a b W).image
    (Sym2.map (quotientHexShift (diagonalLattice n a b) z)) ∈
      TiltedIsing.Impl.RG.markedWitnessFamilyAtBudget (interfaceWitnessConstantOf U) β (interfaceHistoryBudget β) n a b
  have ht : TiltedIsing.Impl.RG.sortingTranslation (z.2 - z.1, -z.1) = z := by
    rcases z with ⟨x, y⟩
    ext <;> simp [TiltedIsing.Impl.RG.sortingTranslation] <;> ring
  have he : (quotientHexShift (diagonalLattice n a b) z : _ → _) =
      TiltedIsing.Impl.RG.canonicalVertexTranslation n a b (z.2 - z.1, -z.1) := by
    funext v
    simp [quotientHexShift, TiltedIsing.Impl.RG.canonicalVertexTranslation, ht]
  rw [he]
  obtain ⟨hsize, root, p, hp⟩ := hW
  let t : HexCoord := (z.2 - z.1, -z.1)
  let p' := TiltedIsing.Impl.RG.hmsosRgSixClassTranslatePresentation p t
  have hpTiles : p'.tiles = (periodicTilePattern n a b W).image
      (Sym2.map (TiltedIsing.Impl.RG.canonicalVertexTranslation n a b t)) := by
    change periodicTilePattern n a b
      (TiltedIsing.Impl.RG.canonicalPatternTranslation t (p.physicalSubpattern p.tiles)) = _
    rw [TiltedIsing.Impl.RG.hmsosRgSixClass_periodicTilePattern_translate,
      p.physicalSubpattern_pattern p.tiles (Finset.Subset.refl _), hp]
  have hs : (periodicTilePattern n a b W).card =
      ((periodicTilePattern n a b W).image
        (Sym2.map (TiltedIsing.Impl.RG.canonicalVertexTranslation n a b t))).card := by
    calc
      _ = p'.tiles.card := p'.size_eq.symm
      _ = _ := congrArg Finset.card hpTiles
  refine ⟨?_, TiltedIsing.Impl.RG.canonicalVertexTranslation n a b t root, hs ▸ p', ?_⟩
  · exact hsize.trans_eq (congrArg (fun k : ℕ => (k : ℝ)) hs)
  · rw [interfacePresentation_tiles_cast hs p']
    exact hpTiles

end
end TiltedIsing.Impl.Transfer
