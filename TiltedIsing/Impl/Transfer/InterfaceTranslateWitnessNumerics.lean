-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateStackAtOne
public import TiltedIsing.Impl.Transfer.InterfaceTranslateDiameter
public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessConnected

/-! # Translation of witness construction and numerical bounds -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance witnessNumericsTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- A family witness construction equation translates at cutoff at least one. -/
theorem interfaceFamilyStackConstruction_translate_of_one_le
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (L R : ℝ) (hL : 1 ≤ L)
    (W : Finset (PeriodicTile n a b))
    (hW : (W : Set _) = periodicStackEnlargement n a b (surfacePlaquetteImage φ.1)
      (familyTiles B) (fun i : ↥(familyPieces B) => i.1) L R) :
    ((periodicTileFinsetShift n a b (diagProj u) W : Finset _) : Set _) =
      periodicStackEnlargement n a b (surfacePlaquetteImage φ'.1)
        (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
        (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
          interfaceAtomTr_injective u h⟩)) => i.1) L R := by
  rw [interfaceFamilyStack_translate_of_one_le u h B L R hL, ← hW]
  simp [periodicTileFinsetShift, Finset.map_eq_image]

/-- Witness size and remainder budgets are invariant at cutoff at least one. -/
theorem interfaceFamilyWitnessBudgets_translate_of_one_le
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (W : Finset (PeriodicTile n a b)) (C R L D : ℝ) (hL : 1 ≤ L) :
    ((periodicTileFinsetShift n a b (diagProj u) W).card : ℝ) ≤
        C * R * (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
          interfaceAtomTr_injective u h⟩)).card ∧
      ((periodicRowRemainder n a b
        (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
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
  have hw : (periodicTileFinsetShift n a b (diagProj u) W).card = W.card := Finset.card_map _
  have hr := interfaceFamilyRowRemainder_translate_of_one_le (hφ' := hφ') u h B L hL
  have hrc : (periodicRowRemainder n a b
      (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
      (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
        interfaceAtomTr_injective u h⟩)) => i.1) L).card =
      (periodicRowRemainder n a b (familyTiles B) (fun i : ↥(familyPieces B) => i.1) L).card := by
    rw [hr, Finset.card_image_of_injective _ (periodicTileShift n a b (diagProj u)).injective]
  rw [hw, ht, hrc]

/-- The two diameter bounds in a family witness are translation invariant. -/
theorem interfaceFamilyWitnessDiameters_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (W : Finset (PeriodicTile n a b)) (C c R L D : ℝ) :
    (periodicCoveredDiameter n a b (periodicPatternSupport n a b
      (periodicTileFinsetShift n a b (diagProj u) W)) ≤
      periodicCoveredDiameter n a b (periodicPatternSupport n a b
        (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))) + C * R ∧
      (C * L / D ≤ c / R ^ 2 →
        c * R * periodicCoveredDiameter n a b (periodicPatternSupport n a b
          (periodicTileFinsetShift n a b (diagProj u) W)) ≤
            (periodicTileFinsetShift n a b (diagProj u) W).card ∧
        periodicCoveredDiameter n a b (periodicPatternSupport n a b
          (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))) ≤
        periodicCoveredDiameter n a b (periodicPatternSupport n a b
          (periodicTileFinsetShift n a b (diagProj u) W)))) ↔
    (periodicCoveredDiameter n a b (periodicPatternSupport n a b W) ≤
      periodicCoveredDiameter n a b (periodicPatternSupport n a b (familyTiles B)) + C * R ∧
      (C * L / D ≤ c / R ^ 2 →
        c * R * periodicCoveredDiameter n a b (periodicPatternSupport n a b W) ≤ W.card ∧
        periodicCoveredDiameter n a b (periodicPatternSupport n a b (familyTiles B)) ≤
          periodicCoveredDiameter n a b (periodicPatternSupport n a b W))) := by
  have ht : familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
      interfaceAtomTr_injective u h⟩) = periodicTileFinsetShift n a b (diagProj u) (familyTiles B) :=
    interfaceFamilyTiles_translate u h B
  rw [ht, interfaceWitnessCoveredDiameter_translate, interfaceWitnessCoveredDiameter_translate]
  change _ ↔ _
  rw [show (periodicTileFinsetShift n a b (diagProj u) W).card = W.card from Finset.card_map _]

/-- The projected-tiling clause of a witness is translation invariant. -/
theorem interfaceFamilyWitnessInTiling_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} (u : Cube)
    (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (W : Finset (PeriodicTile n a b)) :
    ((periodicTileFinsetShift n a b (diagProj u) W : Finset _) : Set _) ⊆
      projectPeriodicTile n a b '' surfacePlaquetteImage φ'.1 ↔
    (W : Set _) ⊆ projectPeriodicTile n a b '' surfacePlaquetteImage φ.1 := by
  have hs : φ' = sosLocalitySurfaceShift (-u) φ := by
    apply Subtype.ext
    rw [h]
    funext c
    simp [physicalInterfaceCubeTranslate, sosLocalitySurfaceShift, sosLocalitySpinShift, sub_eq_add_neg]
  have ht := interfaceWitnessInTiling_translate hφ (-u) W
  simpa [← hs, ← interfacePeriodicTileShift_eq_sos, periodicTileFinsetShift, Finset.map_eq_image] using ht

end
end TiltedIsing.Impl.Transfer
