-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateCover
public import TiltedIsing.Impl.Transfer.InterfaceTranslateRemainder

/-! # Translation of the family-cover row remainder -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The row remainder of the family cover translates with its tiles. -/
theorem interfaceFamilyRowRemainder_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (L : ℝ) (hL : 1 < L) :
    periodicRowRemainder n a b
      (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
      (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
        interfaceAtomTr_injective u h⟩)) => i.1) L =
    (periodicRowRemainder n a b (familyTiles B)
      (fun i : ↥(familyPieces B) => i.1) L).image (periodicTileShift n a b (diagProj u)) := by
  apply interfaceTranslateRowRemainder_of_projectedExistence _ _ _ _ _ L hL
  · simpa [Finset.map_eq_image] using interfaceFamilyTiles_translate u h B
  · intro i J hi
    exact (familyPieces_rows B i.2 hi).2
  · intro i J hi
    exact (familyPieces_rows _ i.2 hi).2
  · intro i
    obtain ⟨q, hq, he⟩ := interfaceFamilyPieces_forward (hφ' := hφ') u h B i.2
    exact ⟨⟨q, hq⟩, he⟩
  · intro i
    obtain ⟨p, hp, he⟩ := interfaceFamilyPieces_backward u h B i.2
    exact ⟨⟨p, hp⟩, he⟩

/-- Translation preserves the cardinality used by the remainder budget. -/
theorem interfaceFamilyRowRemainder_card_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (L : ℝ) (hL : 1 < L) :
    (periodicRowRemainder n a b
      (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
      (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
        interfaceAtomTr_injective u h⟩)) => i.1) L).card =
    (periodicRowRemainder n a b (familyTiles B)
      (fun i : ↥(familyPieces B) => i.1) L).card := by
  rw [interfaceFamilyRowRemainder_translate u h B L hL,
    Finset.card_image_of_injective _ (periodicTileShift n a b (diagProj u)).injective]

end
end TiltedIsing.Impl.Transfer
