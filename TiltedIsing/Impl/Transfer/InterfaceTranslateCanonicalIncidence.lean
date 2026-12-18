-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosWitnessBridges

/-! # Canonical singleton selection for actual stack-cover incidences -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
local instance interfaceTranslateCanonicalIncidenceTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- An actual incidence with one projected tile is assigned a singleton lift. -/
theorem sosStackCoverActualPieceRow_card_one {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C)
    (hcard : ((sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
      (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).card = 1) :
    ∃ e, sosStackCoverActualPieceRow h C i = .inl e := by
  cases i with
  | inl o =>
      exact canonicalProjectedPiece_card_one _ _ _ _ _
        (sosStackCoverOuterOccurrence_hasStackCoverPiece h C o) hcard
  | inr g =>
      exact canonicalProjectedPiece_card_one _ _ _ _ _
        (sosStackCoverInnerOccurrence_hasStackCoverPiece_general h C g) hcard

/-- Equal availability of direction zero makes two nonsingleton selections use the same
row direction. This applies once admissible rows have been transported in both directions. -/
theorem canonicalProjectedPiece_direction_eq_of_zero_iff (n a b : ℕ+)
    (S T : Finset (PeriodicTile n a b)) (v w : StraightRow → Prop)
    (hS : ∃ P : StackCoverPiece, S = projectedPieceTiles n a b P ∧
      ∀ J, P = .inr J → v J)
    (hT : ∃ P : StackCoverPiece, T = projectedPieceTiles n a b P ∧
      ∀ J, P = .inr J → w J)
    (hs : ¬ ∃ e, S = projectedPieceTiles n a b (.inl e))
    (ht : ¬ ∃ e, T = projectedPieceTiles n a b (.inl e))
    (hz : (∃ J, S = projectedPieceTiles n a b (.inr J) ∧ v J ∧ J.direction = 0) ↔
      (∃ J, T = projectedPieceTiles n a b (.inr J) ∧ w J ∧ J.direction = 0)) :
    ∃ J K, canonicalProjectedPiece n a b S v hS = .inr J ∧
      canonicalProjectedPiece n a b T w hT = .inr K ∧ J.direction = K.direction := by
  by_cases h0 : ∃ J, S = projectedPieceTiles n a b (.inr J) ∧ v J ∧ J.direction = 0
  · obtain ⟨J, hJ, dJ⟩ := canonicalProjectedPiece_direction_zero n a b S v hS hs h0
    obtain ⟨K, hK, dK⟩ := canonicalProjectedPiece_direction_zero n a b T w hT ht (hz.mp h0)
    exact ⟨J, K, hJ, hK, dJ.trans dK.symm⟩
  · obtain ⟨J, hJ, dJ⟩ := canonicalProjectedPiece_direction_one n a b S v hS hs h0
    obtain ⟨K, hK, dK⟩ := canonicalProjectedPiece_direction_one n a b T w hT ht
      (fun hk => h0 (hz.mpr hk))
    exact ⟨J, K, hJ, hK, dJ.trans dK.symm⟩

end
end TiltedIsing.Impl.Transfer
