-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateFamilyRemainder
public import TiltedIsing.Impl.Transfer.InterfaceTranslateCoverInverse

/-! # Translation of the numerical witness budgets -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The cardinality budgets in a family witness are invariant under translation. -/
theorem interfaceFamilyWitnessBudgets_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (W : Finset (PeriodicTile n a b)) (C R L D : ℝ) (hL : 1 < L) :
    ((periodicTileFinsetShift n a b (diagProj u) W).card : ℝ) ≤
        C * R * (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
          interfaceAtomTr_injective u h⟩)).card ∧
      ((periodicRowRemainder n a b
        (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
          interfaceAtomTr_injective u h⟩))
        (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
          interfaceAtomTr_injective u h⟩)) => i.1) L).card : ℝ) ≤
        C * L / D * (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
          interfaceAtomTr_injective u h⟩)).card ↔
    (W.card : ℝ) ≤ C * R * (familyTiles B).card ∧
      ((periodicRowRemainder n a b (familyTiles B)
        (fun i : ↥(familyPieces B) => i.1) L).card : ℝ) ≤ C * L / D * (familyTiles B).card := by
  have ht : (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
      interfaceAtomTr_injective u h⟩)).card = (familyTiles B).card := by
    rw [interfaceFamilyTiles_translate u h B, Finset.card_map]
  have hw : (periodicTileFinsetShift n a b (diagProj u) W).card = W.card := by
    exact Finset.card_map _
  rw [hw, ht, interfaceFamilyRowRemainder_card_translate u h B L hL]

/-- Containment of the family tiles in a witness is invariant under translation. -/
theorem interfaceFamilyWitnessContains_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (W : Finset (PeriodicTile n a b)) :
    familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
      interfaceAtomTr_injective u h⟩) ⊆ periodicTileFinsetShift n a b (diagProj u) W ↔
      familyTiles B ⊆ W := by
  rw [interfaceFamilyTiles_translate u h B]
  change (familyTiles B).map (periodicTileShift n a b (diagProj u)).toEmbedding ⊆
    W.map (periodicTileShift n a b (diagProj u)).toEmbedding ↔ _
  simp

end
end TiltedIsing.Impl.Transfer
