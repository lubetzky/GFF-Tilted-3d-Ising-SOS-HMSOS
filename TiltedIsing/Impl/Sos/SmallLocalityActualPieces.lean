-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityActualReferenceSlices

/-! # Nonempty actual incidence pieces under reference transport

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Empty normal-and-slot candidates are discarded on both
sides of the actual slice bijection. No arbitrary row representative is
part of the index, and both outer and inner families are retained.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
  (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) (P : Set OrientedReferenceFace)
  (hfoot : sosSingleComponentFootprint X = P) (hψP : P ⊆ orientedReferenceFaces ψ.1)

/-- The actual nonempty outer incidence indices are in bijection. -/
def sosSmallLocality_actualOuterPieceEquiv :
    let Y := sosPositiveLocality_componentHistoryTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP
    SosStackCoverActualOuterPieceIndex X.history X.component ≃
      SosStackCoverActualOuterPieceIndex Y.history Y.component := by
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let e := sosSmallLocality_actualOuterOccurrenceEquiv (hψ := hψ) X P hfoot hψP
  exact e.subtypeEquiv (fun a => by
    change (sosStackCoverOccurrenceTiles (Sum.inl a)).Nonempty ↔
      (sosStackCoverOccurrenceTiles (Sum.inl (e a))).Nonempty
    rw [sosSmallLocality_occurrence_nonempty_iff, sosSmallLocality_occurrence_nonempty_iff]
    exact (congrArg Set.Nonempty
      (sosSmallLocality_actualOuterOccurrence_faces (hψ := hψ) X P hfoot hψP a)).to_iff)

/-- The actual nonempty inner incidence indices are in bijection in their own quotient. -/
def sosSmallLocality_actualInnerPieceEquiv :
    let Y := sosPositiveLocality_componentHistoryTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP
    SosStackCoverActualInnerPieceIndex X.history X.component ≃
      SosStackCoverActualInnerPieceIndex Y.history Y.component := by
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let e := sosSmallLocality_actualInnerOccurrenceEquiv (hψ := hψ) X P hfoot hψP
  exact e.subtypeEquiv (fun g => by
    change (sosStackCoverOccurrenceTiles (Sum.inr g)).Nonempty ↔
      (sosStackCoverOccurrenceTiles (Sum.inr (e g))).Nonempty
    rw [sosSmallLocality_occurrence_nonempty_iff, sosSmallLocality_occurrence_nonempty_iff]
    exact (congrArg Set.Nonempty
      (sosSmallLocality_actualInnerOccurrence_faces (hψ := hψ) X P hfoot hψP g)).to_iff)

/-- The complete actual slice cover is transported bijectively, retaining the disjoint
outer/inner labels and all their slot and normal incidences (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
def sosSmallLocality_actualPieceEquiv :
    let Y := sosPositiveLocality_componentHistoryTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP
    SosStackCoverActualPieceIndex X.history X.component ≃
      SosStackCoverActualPieceIndex Y.history Y.component :=
  Equiv.sumCongr
    (sosSmallLocality_actualOuterPieceEquiv (hψ := hψ) X P hfoot hψP)
    (sosSmallLocality_actualInnerPieceEquiv (hψ := hψ) X P hfoot hψP)

/-- The actual nonempty pieces retain the exact physical oriented-face slices. -/
theorem sosSmallLocality_actualPieceEquiv_faces
    (i : SosStackCoverActualPieceIndex X.history X.component) :
    sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate i) =
      sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate
        (sosSmallLocality_actualPieceEquiv (hψ := hψ) X P hfoot hψP i)) := by
  cases i with
  | inl a =>
    change sosStackCoverOccurrenceFaces (Sum.inl a.1) = sosStackCoverOccurrenceFaces
      (Sum.inl (sosSmallLocality_actualOuterOccurrenceEquiv (hψ := hψ) X P hfoot hψP a.1))
    exact sosSmallLocality_actualOuterOccurrence_faces (hψ := hψ) X P hfoot hψP a.1
  | inr g =>
    change sosStackCoverOccurrenceFaces (Sum.inr g.1) = sosStackCoverOccurrenceFaces
      (Sum.inr (sosSmallLocality_actualInnerOccurrenceEquiv (hψ := hψ) X P hfoot hψP g.1))
    exact sosSmallLocality_actualInnerOccurrence_faces (hψ := hψ) X P hfoot hψP g.1

end
end TiltedIsing.Impl.Sos
end
