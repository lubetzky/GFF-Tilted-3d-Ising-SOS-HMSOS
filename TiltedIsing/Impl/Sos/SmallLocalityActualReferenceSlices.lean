-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityOccurrenceTransport

/-! # Incidence equivalence for the actual rebased history

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Specialize the direction-labelled occurrence transport to
the proved reference-change construction. Both kinds of incidence use the
actual defect-family equivalences, with their already proved support and
footprint identities.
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

/-- The actual transported outer defect retains its complete quotient support. -/
theorem sosSmallLocality_actualOuter_support (a : HistoryOuterDefect X.history) :
    (sosPositiveLocality_outerHistoryDefectEquiv
      (hφ := hφ) (hψ := hψ) X P hfoot hψP a).1.support = a.1.support := by
  simpa only [sosPositiveLocality_outerHistoryDefectEquiv_apply,
    sosPositiveLocality_outerHistoryDefectMap] using
    sosPositiveLocality_outerDefectTransport_support
      (hφ := hφ) (hψ := hψ) X P hfoot hψP a

/-- The actual transported inner defect retains its separate quotient support. -/
theorem sosSmallLocality_actualInner_support (g : HistoryInnerDefect X.history) :
    (sosPositiveLocality_innerHistoryDefectEquiv
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g).1.support = g.1.support := by
  simpa only [sosPositiveLocality_innerHistoryDefectEquiv_apply,
    sosPositiveLocality_innerHistoryDefectMap] using
    sosPositiveLocality_innerDefectTransport_support
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g (X.allDefectsInComponent (Sum.inr g))

/-- Actual outer normal-and-slot incidence candidates, without an assumed correspondence. -/
def sosSmallLocality_actualOuterOccurrenceEquiv :
    SosStackCoverOuterOccurrence X.history X.component ≃
      SosStackCoverOuterOccurrence
        (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP).history
        (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP).component :=
  sosSmallLocality_outerOccurrenceEquiv X
    (sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    (sosPositiveLocality_outerHistoryDefectEquiv (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    (sosSmallLocality_actualOuter_support (hψ := hψ) X P hfoot hψP)

/-- Actual inner normal-and-slot incidence candidates, keeping their own transverse torus. -/
def sosSmallLocality_actualInnerOccurrenceEquiv :
    SosStackCoverInnerOccurrence X.history X.component ≃
      SosStackCoverInnerOccurrence
        (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP).history
        (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP).component :=
  sosSmallLocality_innerOccurrenceEquiv X
    (sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    (sosPositiveLocality_innerHistoryDefectEquiv (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    (sosSmallLocality_actualInner_support (hψ := hψ) X P hfoot hψP)

/-- Actual outer incidence slices have exactly the same physical oriented faces. -/
theorem sosSmallLocality_actualOuterOccurrence_faces
    (a : SosStackCoverOuterOccurrence X.history X.component) :
    sosStackCoverOccurrenceFaces (Sum.inl a) = sosStackCoverOccurrenceFaces
      (Sum.inl (sosSmallLocality_actualOuterOccurrenceEquiv (hψ := hψ) X P hfoot hψP a)) := by
  unfold sosSmallLocality_actualOuterOccurrenceEquiv
  refine sosSmallLocality_outerOccurrenceEquiv_faces X
    (sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    (sosPositiveLocality_outerHistoryDefectEquiv (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    (sosSmallLocality_actualOuter_support (hψ := hψ) X P hfoot hψP) ?_ a
  intro b
  change historyOuterFootprint X.history b =
    historyOuterFootprint
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      (sosPositiveLocality_outerHistoryDefectMap (hφ := hφ) (hψ := hψ) X P hfoot hψP b)
  exact sosPositiveLocality_outerFootprint_eq (hφ := hφ) (hψ := hψ) X P hfoot hψP b

/-- Actual inner slices retain the common-reference face condition as well as their slot. -/
theorem sosSmallLocality_actualInnerOccurrence_faces
    (g : SosStackCoverInnerOccurrence X.history X.component) :
    sosStackCoverOccurrenceFaces (Sum.inr g) = sosStackCoverOccurrenceFaces
      (Sum.inr (sosSmallLocality_actualInnerOccurrenceEquiv (hψ := hψ) X P hfoot hψP g)) := by
  unfold sosSmallLocality_actualInnerOccurrenceEquiv
  refine sosSmallLocality_innerOccurrenceEquiv_faces X
    (sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    (sosPositiveLocality_innerHistoryDefectEquiv (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    (sosSmallLocality_actualInner_support (hψ := hψ) X P hfoot hψP) ?_ g
  intro b
  exact sosSmallLocality_innerCommonFootprint_eq (hφ := hφ) (hψ := hψ) X P hfoot hψP b

/-- A candidate is an actual nonempty piece precisely when its physical face slice is
nonempty. Passing to quotient face orbits cannot create or destroy nonemptiness. -/
theorem sosSmallLocality_occurrence_nonempty_iff
    {χ : PeriodicTorusSurface n Θ₁ Θ₂} {hχ : IsMonotoneSurface χ.1}
    {h : twoStepHistory n Θ₁ Θ₂ χ hχ}
    {C : (historyOverlapGraph h).ConnectedComponent} (i : SosStackCoverPieceIndex h C) :
    (sosStackCoverOccurrenceTiles i).Nonempty ↔ (sosStackCoverOccurrenceFaces i).Nonempty := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨_, q, hq, _⟩ := Finset.mem_filter.mp ht
    exact ⟨q, hq⟩
  · rintro ⟨q, hq⟩
    have hqχ : q ∈ orientedReferenceFaces χ.1 := by
      cases i with
      | inl a => exact hq.1.1
      | inr g => exact hq.1.2
    exact ⟨⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
      q, hqχ, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, rfl⟩⟩

end
end TiltedIsing.Impl.Sos
end
