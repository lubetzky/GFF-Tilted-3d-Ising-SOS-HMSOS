-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateCanonicalRows
public import TiltedIsing.Impl.Transfer.InterfaceTranslateLowerPieces

/-! # Class-preserving correspondence for lower-cover pieces -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance interfaceTranslateLowerClassesTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Each lower-cover piece with at least two projected tiles has a translated counterpart
with the same row class. -/
theorem interfaceTranslateLowerPieces_class_forward
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    (v : Cube) {p : StackCoverPiece} (hp : p ∈ lowerPieces h C)
    (hcard : 2 ≤ (projectedPieceTiles n a b p).card) :
    ∃ q ∈ lowerPieces (sosLocalityHistoryShift v h)
        ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C),
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) ∧
      ∀ J K, p = .inr J → q = .inr K → rowClass K = rowClass J := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  have hc : 2 ≤ ((sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
      (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).card := by
    rw [sosStackCoverActualPieceRow_occurrence_eq h C i]
    exact hcard
  obtain ⟨J, K, hJ, hK, hclass⟩ := sosActualPieceRow_class_translate_of_card_ge_two h C v i hc
  refine ⟨_, Finset.mem_image.mpr ⟨sosPeriodicStackCoverSliceShift h C v i, Finset.mem_univ _, rfl⟩,
    ?_, ?_⟩
  · have hh := sosPeriodicStackCoverSliceShift_tiles h C v i
    ext q
    simpa only [Finset.mem_image] using
      Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => q ∈ F) hh)
  · intro J' K' hj hk
    change sosStackCoverActualPieceRow h C i = .inr J' at hj
    change sosStackCoverActualPieceRow (sosLocalityHistoryShift v h)
      ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C)
      (sosPeriodicStackCoverSliceShift h C v i) = .inr K' at hk
    have hj' : J = J' := Sum.inr.inj (hJ.symm.trans hj)
    have hk' : K = K' := Sum.inr.inj (hK.symm.trans hk)
    simpa [hj', hk'] using hclass

/-- Every translated lower-cover piece with at least two projected tiles has an original
counterpart with the same row class. -/
theorem interfaceTranslateLowerPieces_class_backward
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    (v : Cube) {q : StackCoverPiece}
    (hq : q ∈ lowerPieces (sosLocalityHistoryShift v h)
      ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C))
    (hcard : 2 ≤ (projectedPieceTiles n a b q).card) :
    ∃ p ∈ lowerPieces h C,
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) ∧
      ∀ J K, p = .inr J → q = .inr K → rowClass K = rowClass J := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
  let e := sosPeriodicStackCoverSliceShift h C v
  let i := e.symm j
  have ht : projectedPieceTiles n a b (sosStackCoverComponentPeriodicPieces
      (sosLocalityHistoryShift v h) ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C) j) =
      (projectedPieceTiles n a b (sosStackCoverComponentPeriodicPieces h C i)).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) := by
    have hh := sosPeriodicStackCoverSliceShift_tiles h C v i
    apply Finset.ext
    intro x
    simpa only [e, i, Equiv.apply_symm_apply, Finset.mem_image] using
      Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => x ∈ F) hh)
  have hc : 2 ≤ ((sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
      (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).card := by
    rw [sosStackCoverActualPieceRow_occurrence_eq h C i]
    have hce := congrArg Finset.card ht
    rw [Finset.card_image_of_injective _ (sosPeriodicTileTranslate n a b (-diagProj v)).injective] at hce
    change 2 ≤ (projectedPieceTiles n a b (sosStackCoverComponentPeriodicPieces h C i)).card
    omega
  obtain ⟨J, K, hJ, hK, hclass⟩ := sosActualPieceRow_class_translate_of_card_ge_two h C v i hc
  refine ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ht, ?_⟩
  intro J' K' hj hk
  change sosStackCoverActualPieceRow h C i = .inr J' at hj
  change sosStackCoverActualPieceRow (sosLocalityHistoryShift v h)
    ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C) j = .inr K' at hk
  have hk0 : sosPeriodicStackCoverSliceShift h C v i = j := e.apply_symm_apply j
  rw [hk0] at hK
  have hj' : J = J' := Sum.inr.inj (hJ.symm.trans hj)
  have hk' : K = K' := Sum.inr.inj (hK.symm.trans hk)
  simpa [hj', hk'] using hclass

end
end TiltedIsing.Impl.Transfer
