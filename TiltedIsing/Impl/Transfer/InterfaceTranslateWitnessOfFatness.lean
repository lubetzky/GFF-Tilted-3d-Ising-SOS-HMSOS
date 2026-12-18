-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateRootedPresentations
public import TiltedIsing.Impl.Transfer.InterfaceTranslateScaleAll

/-! # Witness translation reduced to fatness -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance witnessOfFatnessTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- A family stack witness translates when fatness of its translated pattern is available. -/
theorem interfaceFamilyStackWitness_translate_of_fatness
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (W : Finset (PeriodicTile n a b)) (C c R L D : ℝ) (hL : 1 ≤ L)
    (hw : PeriodicStackWitnessConclusion n a b C c R L D (surfacePlaquetteImage φ.1)
      (familyTiles B) W (fun i : ↥(familyPieces B) => i.1))
    (hfat : ∃ (hε : 0 < C / R + C * L / D) (hr : 0 < R / 2),
      IsFatTorusPattern n a b
        (periodicTilePattern n a b (periodicTileFinsetShift n a b (diagProj u) W) : Set _)
        ⟨C / R + C * L / D, hε⟩ ⟨R / 2, hr⟩) :
    PeriodicStackWitnessConclusion n a b C c R L D (surfacePlaquetteImage φ'.1)
      (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
      (periodicTileFinsetShift n a b (diagProj u) W)
      (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
        interfaceAtomTr_injective u h⟩)) => i.1) := by
  have hn := (interfaceFamilyWitnessBudgets_translate_of_one_le (hφ' := hφ') u h B W C R L D hL).mpr
    ⟨hw.size, hw.remainder_size⟩
  have hd := (interfaceFamilyWitnessDiameters_translate (hφ' := hφ') u h B W C c R L D).mpr
    ⟨hw.diameter, hw.area_diameter⟩
  refine {
    construction := interfaceFamilyStackConstruction_translate_of_one_le (hφ' := hφ') u h B L R hL W hw.construction
    contains := (interfaceFamilyWitnessContains_translate (hφ' := hφ') u h B W).mpr hw.contains
    in_tiling := (interfaceFamilyWitnessInTiling_translate (hφ := hφ) u h W).mpr hw.in_tiling
    connected := (interfaceWitnessConnected_shift (diagProj u) W).mpr hw.connected
    diameter := hd.1
    size := hn.1
    remainder_size := hn.2
    exceptional_counts := ?_
    fatness := hfat
    classes := interfaceFamilyWitnessClasses_translate_of_classes (hφ' := hφ') u h B W C R L D hL hw.classes
    area_diameter := hd.2 }
  rw [interfaceFamilyWitnessExceptionalCounts_translate_of_one_le (hφ' := hφ') u h B L R hL]
  have hT : (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
      interfaceAtomTr_injective u h⟩)).card = (familyTiles B).card := by
    rw [interfaceFamilyTiles_translate u h B, Finset.card_map]
  rw [hT]
  exact hw.exceptional_counts

end
end TiltedIsing.Impl.Transfer
