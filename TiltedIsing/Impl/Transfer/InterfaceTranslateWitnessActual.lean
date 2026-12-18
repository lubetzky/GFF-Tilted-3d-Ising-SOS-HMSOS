-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateFlatArea

/-! # Forward translation of actual family witnesses -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Every family stack witness transports at cutoff at least one. -/
theorem interfaceFamilyStackWitness_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (W : Finset (PeriodicTile n a b)) (C c R L D : ℝ) (hL : 1 ≤ L)
    (hw : PeriodicStackWitnessConclusion n a b C c R L D (surfacePlaquetteImage φ.1)
      (familyTiles B) W (fun i : ↥(familyPieces B) => i.1)) :
    PeriodicStackWitnessConclusion n a b C c R L D (surfacePlaquetteImage φ'.1)
      (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
      (periodicTileFinsetShift n a b (diagProj u) W)
      (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
        interfaceAtomTr_injective u h⟩)) => i.1) := by
  apply interfaceFamilyStackWitness_translate_of_fatness u h B W C c R L D hL hw
  obtain ⟨hε, hr, hf⟩ := hw.fatness
  exact ⟨hε, hr, interfaceWitnessFatness_translate (diagProj u) W _ _ hf⟩

/-- Every actual interface witness has its translated witness. -/
theorem interfaceWitnessAt_translate
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} (M M' : RootingVolumeTorusTiling n a b)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M)) (W : Finset (PeriodicTile n a b))
    (hw : InterfaceWitnessAt U β M B W) :
    InterfaceWitnessAt U β M' (B.map ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩)
      (periodicTileFinsetShift n a b (diagProj u) W) := by
  have hR : 0 < historyRadius β := by
    obtain ⟨_, hr, _⟩ := hw.2.1.fatness
    linarith
  have hL := interfaceHistoryLength_ge_one_of_radius_pos β hR
  refine ⟨(interfaceExpandedComponentLowCost_translate M M' β u hφ B).mpr hw.1, ?_, ?_, ?_⟩
  · exact interfaceFamilyStackWitness_translate u hφ B W interfaceCoverC interfaceCoverc
      (historyRadius β) (historyLength β) (interfaceHistoryBudget β) hL hw.2.1
  · exact interfaceSixClassFamily_shift U β (diagProj u) W hw.2.2.1
  · change interfaceHistoryBudget β ≤ ((W.map (periodicTileShift n a b (diagProj u)).toEmbedding).card : ℝ)
    simpa only [Finset.card_map] using hw.2.2.2

end
end TiltedIsing.Impl.Transfer
