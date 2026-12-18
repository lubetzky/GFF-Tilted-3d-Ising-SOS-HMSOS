-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateCanonicalIncidence

/-! # Canonical selector for chart incidences -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
local instance chartCanonicalTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- The actual incidence has a projected piece with an admissible row representative. -/
theorem sosActualIncidence_hasPiece {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) :
    ∃ P : StackCoverPiece,
      (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) = projectedPieceTiles n a b P ∧
      ∀ J, P = .inr J → (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
        Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _) := by
  cases i with
  | inl o => exact sosStackCoverOuterOccurrence_hasStackCoverPiece h C o
  | inr g => exact sosStackCoverInnerOccurrence_hasStackCoverPiece_general h C g

/-- The actual selector is the canonical projected-piece selector. -/
theorem sosStackCoverActualPieceRow_eq_canonicalProjectedPiece {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) :
    sosStackCoverActualPieceRow h C i = canonicalProjectedPiece n a b
      ((sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)))
      (fun J => (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
        Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _))
      (sosActualIncidence_hasPiece h C i) := by
  cases i <;> rfl

/-- For a nonsingleton incidence, the chosen row has direction zero exactly when
an admissible direction-zero representative of its projected tiles exists. -/
theorem sosActualPieceRow_direction_zero_iff_of_nonSingleton {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C)
    (hs : ¬ ∃ e, (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
          projectedPieceTiles n a b (.inl e)) :
    (∃ J, sosStackCoverActualPieceRow h C i = .inr J ∧ J.direction = 0) ↔
    (∃ J, (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
          projectedPieceTiles n a b (.inr J) ∧
      ((J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
        Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _)) ∧ J.direction = 0) := by
  rw [sosStackCoverActualPieceRow_eq_canonicalProjectedPiece]
  constructor
  · rintro ⟨J, hJ, hd⟩
    have spec := canonicalProjectedPiece_spec n a b _ _ (sosActualIncidence_hasPiece h C i)
    exact ⟨J, by simpa only [hJ] using spec.1, spec.2 J hJ, hd⟩
  · intro hz
    exact canonicalProjectedPiece_direction_zero n a b _ _ (sosActualIncidence_hasPiece h C i) hs hz

/-- The selected row's direction-zero test in terms of admissible representatives. -/
theorem sosStackCoverActualPieceRow_direction_zero_iff {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) (J : StraightRow)
    (hJ : sosStackCoverActualPieceRow h C i = .inr J) :
    J.direction = 0 ↔
    (∃ K, (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
          projectedPieceTiles n a b (.inr K) ∧
      ((K.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
        Set.InjOn (projectPeriodicTile n a b) (K.tiles : Set _)) ∧ K.direction = 0) := by
  have hs : ¬ ∃ e, (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
      (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
        projectedPieceTiles n a b (.inl e) := by
    rintro ⟨e, he⟩
    have hc : ((sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).card = 1 := by
      rw [he]
      simp [projectedPieceTiles]
    obtain ⟨e', he'⟩ := sosStackCoverActualPieceRow_card_one h C i hc
    rw [hJ] at he'
    cases he'
  have hh := sosActualPieceRow_direction_zero_iff_of_nonSingleton h C i hs
  constructor
  · intro hd
    exact hh.mp ⟨J, hJ, hd⟩
  · intro hr
    obtain ⟨K, hK, hd⟩ := hh.mpr hr
    rw [hJ] at hK
    cases hK
    exact hd

end
end TiltedIsing.Impl.Transfer
