-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLowerCover
public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicHistorySlices

/-! # Projected lower-cover pieces under translation -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
variable {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}

/-- Every lower-cover piece has a translated counterpart with the corresponding projected tiles. -/
theorem interfaceTranslateLowerPieces_forward
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    (v : Cube) {p : StackCoverPiece} (hp : p ∈ lowerPieces h C) :
    ∃ q ∈ lowerPieces (sosLocalityHistoryShift v h)
        (SimpleGraph.Iso.connectedComponentEquiv (sosLocalityHistoryShift_graphIso v h) C),
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  refine ⟨_, Finset.mem_image.mpr ⟨sosPeriodicStackCoverSliceShift h C v i, Finset.mem_univ _, rfl⟩, ?_⟩
  exact sosPeriodicStackCoverSliceShift_tiles h C v i

/-- Every translated lower-cover piece has a counterpart in the original cover. -/
theorem interfaceTranslateLowerPieces_backward
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    (v : Cube) {q : StackCoverPiece}
    (hq : q ∈ lowerPieces (sosLocalityHistoryShift v h)
        (SimpleGraph.Iso.connectedComponentEquiv (sosLocalityHistoryShift_graphIso v h) C)) :
    ∃ p ∈ lowerPieces h C,
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
  let e := sosPeriodicStackCoverSliceShift h C v
  refine ⟨_, Finset.mem_image.mpr ⟨e.symm j, Finset.mem_univ _, rfl⟩, ?_⟩
  have ht := sosPeriodicStackCoverSliceShift_tiles h C v (e.symm j)
  change projectedPieceTiles n a b (sosStackCoverComponentPeriodicPieces _ _ (e (e.symm j))) = _ at ht
  simpa only [Equiv.apply_symm_apply] using ht

end
end TiltedIsing.Impl.Transfer
