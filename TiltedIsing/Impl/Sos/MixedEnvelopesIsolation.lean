-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesIsolationIncidence

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance isolationTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Isolation retains exactly the set of normal-and-slot slice patterns. -/
theorem sosIsolatedOccurrence_range (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    Set.range (fun i : SosStackCoverActualPieceIndex h C =>
        (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) =
      Set.range (fun j : SosStackCoverActualPieceIndex
          (sosSelectedTwoStepHistory h (fun D => D = C)) (sosEnlargedIsolatedComponent h C) =>
        (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate j)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) := by
  ext P
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | inl i =>
      have he := sosOccurrenceTiles_eq_of_faces_eq _ _ (sosIsolatedOuterOccurrence_faces h C i.1)
      let j : SosStackCoverActualOuterPieceIndex
          (sosSelectedTwoStepHistory h (fun D => D = C)) (sosEnlargedIsolatedComponent h C) :=
        ⟨sosIsolatedOuterOccurrence h C i.1, he.symm ▸ i.2⟩
      exact ⟨Sum.inl j, congrArg (Finset.image sosStackCoverTileToPeriodicTile) he⟩
    | inr i =>
      have he := sosOccurrenceTiles_eq_of_faces_eq _ _ (sosIsolatedInnerOccurrence_faces h C i.1)
      let j : SosStackCoverActualInnerPieceIndex
          (sosSelectedTwoStepHistory h (fun D => D = C)) (sosEnlargedIsolatedComponent h C) :=
        ⟨sosIsolatedInnerOccurrence h C i.1, he.symm ▸ i.2⟩
      exact ⟨Sum.inr j, congrArg (Finset.image sosStackCoverTileToPeriodicTile) he⟩
  · rintro ⟨j, rfl⟩
    cases j with
    | inl j =>
      obtain ⟨i, hi⟩ := sosIsolatedOuterOccurrence_surjective h C j.1
      have he := sosOccurrenceTiles_eq_of_faces_eq _ _ (sosIsolatedOuterOccurrence_faces h C i)
      rw [hi] at he
      let a : SosStackCoverActualOuterPieceIndex h C := ⟨i, he ▸ j.2⟩
      exact ⟨Sum.inl a, congrArg (Finset.image sosStackCoverTileToPeriodicTile) he.symm⟩
    | inr j =>
      obtain ⟨i, hi⟩ := sosIsolatedInnerOccurrence_surjective h C j.1
      have he := sosOccurrenceTiles_eq_of_faces_eq _ _ (sosIsolatedInnerOccurrence_faces h C i)
      rw [hi] at he
      let a : SosStackCoverActualInnerPieceIndex h C := ⟨i, he ▸ j.2⟩
      exact ⟨Sum.inr a, congrArg (Finset.image sosStackCoverTileToPeriodicTile) he.symm⟩

/-- The physical footprint of the isolated component equals the original footprint. -/
theorem sosEnlargedIsolatedComponent_footprint (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    Interface.historyFootprint (sosSelectedTwoStepHistory h (fun D => D = C))
      (sosEnlargedIsolatedComponent h C) = Interface.historyFootprint h C := by
  rw [← sosGrouping_singleComponent_rawFootprint h C]
  ext q
  simp only [Interface.historyFootprint, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨d, _, hq⟩
    exact ⟨d, hq⟩
  · rintro ⟨d, hq⟩
    exact ⟨d, sosEnlargedIsolatedComponent_mem h C d, hq⟩

/-- Isolation preserves the base pattern exactly in the periodic lozenge carrier. -/
theorem sosEnlargedIsolatedComponent_tiles (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentPeriodicTiles (sosSelectedTwoStepHistory h (fun D => D = C))
      (sosEnlargedIsolatedComponent h C) = sosStackCoverComponentPeriodicTiles h C := by
  unfold sosStackCoverComponentPeriodicTiles sosStackCoverComponentFaceTiles
  rw [sosEnlargedIsolatedComponent_footprint]

/-- The sole isolated component has exactly the original allocated component excess. -/
theorem sosEnlargedIsolatedComponent_excess (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosComponentTotalExcess (sosSelectedTwoStepHistory h (fun D => D = C))
      (sosEnlargedIsolatedComponent h C) = sosComponentTotalExcess h C := by
  let k := sosSelectedTwoStepHistory h (fun D => D = C)
  letI : Subsingleton (historyOverlapGraph k).ConnectedComponent :=
    (sosGrouping_singleComponent_connected h C).preconnected.subsingleton_connectedComponent
  have hsum := sosPositiveHistory_excess_eq_sum_componentExcess k
  have he : (∑ D : (historyOverlapGraph k).ConnectedComponent, sosComponentTotalExcess k D) =
      sosComponentTotalExcess k (sosEnlargedIsolatedComponent h C) :=
    Finset.sum_eq_single _ (fun D _ hne => (hne (Subsingleton.elim _ _)).elim)
      (fun hnot => (hnot (Finset.mem_univ _)).elim)
  exact (he.symm.trans hsum).trans (sosGrouping_componentHistory_excess h C)

/-- The deterministic selected pattern `Q(C)` is unchanged under deletion of the other
history components (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). Both branches use exact footprint and excess identities;
the low branch also preserves every retained row and uncovered remainder. -/
theorem sosEnlargedComponentPattern_isolation {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosEnlargedComponentPattern S (sosSelectedTwoStepHistory h (fun D => D = C))
      (sosEnlargedIsolatedComponent h C) = sosEnlargedComponentPattern S h C := by
  apply sosEnlargedComponentPattern_eq_of_data_eq
  · exact sosEnlargedIsolatedComponent_tiles h C
  · exact sosEnlargedIsolatedComponent_excess h C
  · exact (sosPieceRange_eq_of_occurrenceRange_eq _ _ _ _ (sosIsolatedOccurrence_range h C)).symm

end
end TiltedIsing.Impl.Sos
end
