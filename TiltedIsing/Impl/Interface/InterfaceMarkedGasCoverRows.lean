-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyCover

/-! # Rows in the expanded-component cover -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The extra pieces added for expanded footprints are all singletons. Thus every
row in the family cover already occurs in a constituent atom cover. -/
theorem familyPieces_row_mem_iff
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)) (J : StraightRow) :
    Sum.inr J ∈ familyPieces B ↔ ∃ a ∈ B, Sum.inr J ∈ atomPieces a := by
  simp only [familyPieces, Finset.mem_union, Finset.mem_biUnion, extraPieces,
    Finset.mem_image, Sum.inl_ne_inr, and_false, exists_false, or_false]

/-- Each row of the expanded cover comes either from a lower sorting component
or from a third-stage vertical defect of a constituent atom. -/
theorem familyPieces_row_mem_iff_lower_or_vertical
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)) (J : StraightRow) :
    Sum.inr J ∈ familyPieces B ↔
      ∃ a ∈ B, (∃ C, Sum.inr J ∈ lowerPieces a.history.lower C) ∨
        ∃ d ∈ a.history.verticalDefects,
          Sum.inr J ∈ thirdStagePieces φ.1 (axisDefectStackCoverSlots d) := by
  rw [familyPieces_row_mem_iff]
  simp only [mem_atomPieces_iff]

/-- The projected tiles of a lower-cover row are the tiles of one actual
incidence. This uses the public occurrence specification of the piece choice. -/
theorem lowerPieces_row_occurrence_tiles
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) (J : StraightRow)
    (hJ : Sum.inr J ∈ lowerPieces h C) :
    ∃ i : SosStackCoverActualPieceIndex h C,
      (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hJ
  refine ⟨i, ?_⟩
  have hs := sosStackCoverActualPieceRow_occurrence_eq h C i
  change sosStackCoverActualPieceRow h C i = Sum.inr J at hi
  rw [hi] at hs
  ext x
  simpa only [Finset.mem_image] using Iff.of_eq (congrArg (fun s => x ∈ s) hs)

end
end TiltedIsing.Impl.Interface
