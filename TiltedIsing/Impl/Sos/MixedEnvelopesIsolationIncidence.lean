-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesWitnessReindex

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance isolationIncidenceTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The sole component after isolating one source history component. -/
def sosEnlargedIsolatedComponent (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    (historyOverlapGraph (sosSelectedTwoStepHistory h (fun D => D = C))).ConnectedComponent :=
  (sosGrouping_componentOfConnected _ (sosGrouping_singleComponent_connected h C)).component

theorem sosEnlargedIsolatedComponent_mem (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent)
    (d : HistoryDefect (sosSelectedTwoStepHistory h (fun D => D = C))) :
    d ∈ (sosEnlargedIsolatedComponent h C).supp := by
  letI : Subsingleton (historyOverlapGraph
      (sosSelectedTwoStepHistory h (fun D => D = C))).ConnectedComponent :=
    (sosGrouping_singleComponent_connected h C).preconnected.subsingleton_connectedComponent
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr (Subsingleton.elim _ _)

/-- A retained outer normal-and-slot incidence in the isolated component. -/
def sosIsolatedOuterOccurrence (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) (i : SosStackCoverOuterOccurrence h C) :
    SosStackCoverOuterOccurrence (sosSelectedTwoStepHistory h (fun D => D = C))
      (sosEnlargedIsolatedComponent h C) := by
  let a := i.1.1
  have ha : (historyOverlapGraph h).connectedComponentMk (Sum.inl a) = C :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp i.2.1
  let a' : HistoryOuterDefect (sosSelectedTwoStepHistory h (fun D => D = C)) :=
    ⟨a.1, Finset.mem_filter.mpr ⟨a.2, a.2, ha⟩⟩
  exact ⟨(a', i.1.2), sosEnlargedIsolatedComponent_mem h C (Sum.inl a'), i.2.2⟩

/-- A retained inner normal-and-slot incidence, with its support unchanged under rebasing. -/
def sosIsolatedInnerOccurrence (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) (i : SosStackCoverInnerOccurrence h C) :
    SosStackCoverInnerOccurrence (sosSelectedTwoStepHistory h (fun D => D = C))
      (sosEnlargedIsolatedComponent h C) := by
  let g := i.1.1
  have hg : (historyOverlapGraph h).connectedComponentMk (Sum.inr g) = C :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp i.2.1
  let g' := sosGrouping_selectedInner h (fun D => D = C) ⟨g, hg⟩
  refine ⟨(g', i.1.2), sosEnlargedIsolatedComponent_mem h C (Sum.inr g'), ?_⟩
  have hs : g'.1.support = g.1.support := sosSelectedInnerRebaseIndex_support h _ _
  simpa only [axisDefectStackCoverSlots, hs] using i.2.2

/-- Deletion retains the whole physical normal-and-slot slice, not just its cardinality. -/
theorem sosIsolatedOuterOccurrence_faces (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) (i : SosStackCoverOuterOccurrence h C) :
    sosStackCoverOccurrenceFaces (Sum.inl (sosIsolatedOuterOccurrence h C i)) =
      sosStackCoverOccurrenceFaces (Sum.inl i) := rfl

theorem sosIsolatedInnerOccurrence_faces (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) (i : SosStackCoverInnerOccurrence h C) :
    sosStackCoverOccurrenceFaces (Sum.inr (sosIsolatedInnerOccurrence h C i)) =
      sosStackCoverOccurrenceFaces (Sum.inr i) := by
  have hg : (historyOverlapGraph h).connectedComponentMk (Sum.inr i.1.1) = C :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp i.2.1
  have hf := sosGrouping_selectedInnerFootprint h (fun D => D = C) ⟨i.1.1, hg⟩
  exact congrArg (fun A : Set OrientedReferenceFace =>
    {q | q ∈ A ∩ orientedReferenceFaces φ.1 ∧
      q.1.2 = sosInnerPieceNormal i.1.2.2 ∧
      (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 1) = i.1.2.1}) hf

/-- Equal physical slices give equal quotient incidence tile sets. -/
theorem sosOccurrenceTiles_eq_of_faces_eq
    {h k : twoStepHistory n Θ₁ Θ₂ φ hφ}
    {C : (historyOverlapGraph h).ConnectedComponent} {D : (historyOverlapGraph k).ConnectedComponent}
    (i : SosStackCoverPieceIndex h C) (j : SosStackCoverPieceIndex k D)
    (he : sosStackCoverOccurrenceFaces i = sosStackCoverOccurrenceFaces j) :
    sosStackCoverOccurrenceTiles i = sosStackCoverOccurrenceTiles j := by
  unfold sosStackCoverOccurrenceTiles
  simp only [he]

/-- No outer incidence is created by isolation. -/
theorem sosIsolatedOuterOccurrence_surjective (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    Function.Surjective (sosIsolatedOuterOccurrence h C) := by
  intro i
  obtain ⟨ha, ha', hk⟩ := Finset.mem_filter.mp i.1.1.2
  let a : HistoryOuterDefect h := ⟨i.1.1.1, ha⟩
  let j : SosStackCoverOuterOccurrence h C :=
    ⟨(a, i.1.2), (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr hk, i.2.2⟩
  exact ⟨j, Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)⟩

/-- No inner incidence is created by isolation; rebasing has an actual preimage defect. -/
theorem sosIsolatedInnerOccurrence_surjective (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    Function.Surjective (sosIsolatedInnerOccurrence h C) := by
  intro i
  obtain ⟨g, _, hg⟩ := Finset.mem_image.mp i.1.1.2
  have hs : i.1.1.1.support = g.1.1.support := by
    rw [← hg]
    exact sosSelectedInnerRebaseIndex_support h _ _
  let j : SosStackCoverInnerOccurrence h C :=
    ⟨(g.1, i.1.2), (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr g.2, by
      simpa only [axisDefectStackCoverSlots, hs] using i.2.2⟩
  refine ⟨j, Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)⟩
  exact hg

end
end TiltedIsing.Impl.Sos
end
