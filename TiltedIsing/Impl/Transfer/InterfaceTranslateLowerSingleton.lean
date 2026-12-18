-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateLowerAtomClasses

/-! # Singleton exclusion for lower-cover rows -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance lowerSingletonTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- A nonempty projected lower-cover row has at least two tiles: one tile is selected
as a singleton piece. -/
theorem interfaceLowerPiece_row_card_ge_two
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    {p : StackCoverPiece} (hp : p ∈ lowerPieces h C)
    (hpos : 1 ≤ (projectedPieceTiles n a b p).card)
    {J : StraightRow} (hrow : p = .inr J) :
    2 ≤ (projectedPieceTiles n a b p).card := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  by_contra hn
  have hc : (projectedPieceTiles n a b (sosStackCoverComponentPeriodicPieces h C i)).card = 1 := by omega
  have hc' : ((sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
      (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).card = 1 := by
    rw [sosStackCoverActualPieceRow_occurrence_eq h C i]
    exact hc
  obtain ⟨e, he⟩ := sosStackCoverActualPieceRow_card_one h C i hc'
  change sosStackCoverActualPieceRow h C i = .inr J at hrow
  rw [he] at hrow
  cases hrow

/-- A nonempty projected row in an atom's lower cover has at least two tiles. -/
theorem interfaceAtomLowerPiece_row_card_ge_two
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (G : @InterfaceProposedGroupHistory n a b φ hφ)
    {p : StackCoverPiece} (hp : p ∈ atomLowerPieces G)
    (hpos : 1 ≤ (projectedPieceTiles n a b p).card)
    {J : StraightRow} (hrow : p = .inr J) :
    2 ≤ (projectedPieceTiles n a b p).card := by
  obtain ⟨C, _, hp⟩ := Finset.mem_biUnion.mp hp
  exact interfaceLowerPiece_row_card_ge_two G.history.lower C hp hpos hrow

end
end TiltedIsing.Impl.Transfer
