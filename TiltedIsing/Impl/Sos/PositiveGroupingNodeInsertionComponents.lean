-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeInsertionGraph
public import TiltedIsing.Impl.Sos.PositiveGroupingNodeRoundTrip

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {ι : Type*}

/-- Each independently inserted component maps its entire local overlap graph into the joint
history, preserving every edge. -/
noncomputable def sosGrouping_insertionLocalHom (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) (i : {i // i ∈ I}) :
    historyOverlapGraph (sosIndependentHistoryComponentHistory (X i.1)) →g
      historyOverlapGraph (sosIndependentInsertedHistory I X hd) where
  toFun d := sosGrouping_insertedLabelEquiv I X hd ⟨i, d⟩
  map_rel' := by
    intro a b hab
    change _ ≠ _ ∧ _
    refine ⟨?_, ?_⟩
    · intro he
      have hlabel := (sosGrouping_insertedLabelEquiv I X hd).injective he
      exact hab.1 (by simpa using hlabel)
    · rw [sosGrouping_insertedLabelEquiv_footprint,
        sosGrouping_insertedLabelEquiv_footprint]
      exact hab.2

/-- Choose one label in a nonempty isolated component to name its joint component. The
resulting component is independent of that label by local connectedness. -/
noncomputable def sosGrouping_insertionRoot (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ) (i : {i // i ∈ I}) :
    HistoryDefect (sosIndependentHistoryComponentHistory (X i.1)) :=
  Classical.choice (sosGrouping_singleComponent_connected
    (X i.1).history (X i.1).component).nonempty

noncomputable def sosGrouping_insertedComponent (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) (i : {i // i ∈ I}) :
    (historyOverlapGraph (sosIndependentInsertedHistory I X hd)).ConnectedComponent :=
  (historyOverlapGraph (sosIndependentInsertedHistory I X hd)).connectedComponentMk
    (sosGrouping_insertionLocalHom I X hd i (sosGrouping_insertionRoot I X i))

/-- All labels of one input component belong to its named joint component. -/
theorem sosGrouping_insertedComponent_label (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (i : {i // i ∈ I})
    (a : HistoryDefect (sosIndependentHistoryComponentHistory (X i.1))) :
    (historyOverlapGraph (sosIndependentInsertedHistory I X hd)).connectedComponentMk
        (sosGrouping_insertedLabelEquiv I X hd ⟨i, a⟩) =
      sosGrouping_insertedComponent I X hd i := by
  apply SimpleGraph.ConnectedComponent.sound
  exact ((sosGrouping_singleComponent_connected (X i.1).history (X i.1).component).preconnected
    a (sosGrouping_insertionRoot I X i)).map (sosGrouping_insertionLocalHom I X hd i)

/-- A path in the joint history cannot change the owner of a defect label. -/
theorem sosGrouping_insertedReachable_same_owner (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (a b : HistoryDefect (sosIndependentInsertedHistory I X hd))
    (hab : (historyOverlapGraph (sosIndependentInsertedHistory I X hd)).Reachable a b) :
    ((sosGrouping_insertedLabelEquiv I X hd).symm a).1 =
      ((sosGrouping_insertedLabelEquiv I X hd).symm b).1 := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    apply Eq.trans _ ih
    apply sosGrouping_insertedAdj_same_owner I X hd
    simpa only [Equiv.apply_symm_apply] using hab

/-- Input components are in bijection with the actual overlap components after insertion:
independent insertion creates exactly those components and no additional one. -/
theorem sosGrouping_insertedComponent_bijective (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    Function.Bijective (sosGrouping_insertedComponent I X hd) := by
  constructor
  · intro i j hij
    have hp := SimpleGraph.ConnectedComponent.exact hij
    have ho := sosGrouping_insertedReachable_same_owner I X hd _ _ hp
    change ((sosGrouping_insertedLabelEquiv I X hd).symm
      (sosGrouping_insertedLabelEquiv I X hd ⟨i, sosGrouping_insertionRoot I X i⟩)).1 =
      ((sosGrouping_insertedLabelEquiv I X hd).symm
        (sosGrouping_insertedLabelEquiv I X hd ⟨j, sosGrouping_insertionRoot I X j⟩)).1 at ho
    simpa only [Equiv.symm_apply_apply] using ho
  · intro C
    obtain ⟨d, hdC⟩ := C.exists_rep
    let a := (sosGrouping_insertedLabelEquiv I X hd).symm d
    refine ⟨a.1, ?_⟩
    have he := sosGrouping_insertedComponent_label I X hd a.1 a.2
    have hround : sosGrouping_insertedLabelEquiv I X hd a = d :=
      (sosGrouping_insertedLabelEquiv I X hd).apply_symm_apply d
    rw [hround] at he
    exact he.symm.trans hdC

noncomputable def sosGrouping_insertedComponentEquiv (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    {i // i ∈ I} ≃
      (historyOverlapGraph (sosIndependentInsertedHistory I X hd)).ConnectedComponent :=
  Equiv.ofBijective _ (sosGrouping_insertedComponent_bijective I X hd)

end TiltedIsing.Impl.Sos

end
