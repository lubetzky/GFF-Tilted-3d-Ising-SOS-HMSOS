-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateCover
public import TiltedIsing.Impl.Transfer.InterfaceTranslateTiles

/-! # Inverse translation for six-class witnesses -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Opposite tile translations cancel. -/
theorem interfacePeriodicTileShift_neg (n a b : ℕ+) (z : HexCoord)
    (q : PeriodicTile n a b) :
    periodicTileShift n a b (-z) (periodicTileShift n a b z q) = q := by
  rcases q with ⟨⟨x, c⟩, i⟩
  simp [periodicTileShift, quotientHexShift, add_assoc]

/-- Opposite translations cancel on finite tile sets. -/
theorem interfacePeriodicTileFinsetShift_neg (n a b : ℕ+) (z : HexCoord)
    (W : Finset (PeriodicTile n a b)) :
    periodicTileFinsetShift n a b (-z) (periodicTileFinsetShift n a b z W) = W := by
  ext q
  change q ∈ (W.map (periodicTileShift n a b z).toEmbedding).map
    (periodicTileShift n a b (-z)).toEmbedding ↔ q ∈ W
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨p, ⟨r, hr, rfl⟩, h⟩
    have he : r = q := by simpa only [interfacePeriodicTileShift_neg] using h
    simpa [he] using hr
  · intro hq
    exact ⟨_, ⟨q, hq, rfl⟩, interfacePeriodicTileShift_neg n a b z q⟩

/-- Six-class membership is invariant in both directions under tile translation. -/
theorem interfaceSixClassFamily_shift_iff
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n a b : ℕ+}
    (z : HexCoord) (W : Finset (PeriodicTile n a b)) :
    periodicTilePattern n a b (periodicTileFinsetShift n a b z W) ∈
      interfaceSixClassFamily U β n a b ↔
    periodicTilePattern n a b W ∈ interfaceSixClassFamily U β n a b := by
  constructor
  · intro h
    have hh := interfaceSixClassFamily_shift U β (-z) _ h
    simpa only [interfacePeriodicTileFinsetShift_neg] using hh
  · exact interfaceSixClassFamily_shift U β z W

/-- The geometric witness conclusion is the only remaining transport needed for
witness correspondence. -/
theorem interfaceWitnessAt_translate_of_stackCorrespondence
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} (M M' : RootingVolumeTorusTiling n a b)
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (B : Finset (InterfaceAtomOf M)) (W : Finset (PeriodicTile n a b))
    (hs : PeriodicStackWitnessConclusion n a b interfaceCoverC interfaceCoverc
      (historyRadius β) (historyLength β) (interfaceHistoryBudget β)
      (surfacePlaquetteImage (interfaceReferenceSurface M').1)
      (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := sosPhysicalImageReference_monotone M') u hφ, interfaceAtomTr_injective u hφ⟩))
      (periodicTileFinsetShift n a b (diagProj u) W)
      (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := sosPhysicalImageReference_monotone M') u hφ,
        interfaceAtomTr_injective u hφ⟩)) => i.1) ↔
      PeriodicStackWitnessConclusion n a b interfaceCoverC interfaceCoverc
      (historyRadius β) (historyLength β) (interfaceHistoryBudget β)
      (surfacePlaquetteImage (interfaceReferenceSurface M).1) (familyTiles B) W
      (fun i : ↥(familyPieces B) => i.1)) :
    InterfaceWitnessAt U β M' (B.map ⟨interfaceAtomTr (hφ0' := sosPhysicalImageReference_monotone M') u hφ, interfaceAtomTr_injective u hφ⟩)
      (periodicTileFinsetShift n a b (diagProj u) W) ↔ InterfaceWitnessAt U β M B W := by
  unfold InterfaceWitnessAt
  have hc := interfaceExpandedComponentLowCost_translate M M' β u hφ B
  dsimp only at hc
  rw [hc, hs, interfaceSixClassFamily_shift_iff]
  change _ ↔ _
  rw [show (periodicTileFinsetShift n a b (diagProj u) W).card = W.card by
    change (W.map (periodicTileShift n a b (diagProj u)).toEmbedding).card = W.card
    exact Finset.card_map _]

end
end TiltedIsing.Impl.Transfer
