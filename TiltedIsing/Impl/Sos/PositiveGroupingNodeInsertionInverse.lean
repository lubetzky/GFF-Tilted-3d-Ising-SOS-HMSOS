-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeStateExt

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {ι : Type*}

/-- Isolate the joint component belonging to one independently inserted component. -/
noncomputable def sosGrouping_insertedRestriction (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) (i : {i // i ∈ I}) :
    twoStepHistory n Θ₁ Θ₂ φ hφ :=
  sosSelectedTwoStepHistory (sosIndependentInsertedHistory I X hd)
    (fun C => C = sosGrouping_insertedComponent I X hd i)

/-- Isolating a joint component restores exactly its original outer family. -/
theorem sosGrouping_insertedRestriction_outer (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) (i : {i // i ∈ I}) :
    (sosGrouping_insertedRestriction I X hd i).outerDefects =
      (sosIndependentHistoryComponentHistory (X i.1)).outerDefects := by
  let H := sosIndependentInsertedHistory I X hd
  let e := sosGrouping_insertedLabelEquiv I X hd
  ext d
  change d ∈ sosSelectedOuterSubfamily H
      (fun C => C = sosGrouping_insertedComponent I X hd i) ↔ _
  constructor
  · intro hd'
    obtain ⟨hdH, hdH', hcomp⟩ := Finset.mem_filter.mp hd'
    let a : HistoryOuterDefect H := ⟨d, hdH⟩
    obtain ⟨⟨j, b⟩, he⟩ := e.surjective (Sum.inl a)
    cases b with
    | inl b =>
      have hv := congrArg (fun a : HistoryOuterDefect H => a.1) (Sum.inl.inj he)
      have hj := sosGrouping_insertedComponent_label I X hd j (Sum.inl b)
      rw [he] at hj
      have hji := (sosGrouping_insertedComponent_bijective I X hd).1
        (hj.symm.trans hcomp)
      cases hji
      change b.1 = d at hv
      exact hv ▸ b.2
    | inr b => cases he
  · intro hd'
    have hdH : d ∈ H.outerDefects := Finset.mem_biUnion.mpr ⟨i.1, i.2, hd'⟩
    refine Finset.mem_filter.mpr ⟨hdH, hdH, ?_⟩
    exact sosGrouping_insertedComponent_label I X hd i (Sum.inl ⟨d, hd'⟩)

/-- Restoring the outer family restores the local intermediate reference exactly. -/
theorem sosGrouping_insertedRestriction_intermediate (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) (i : {i // i ∈ I}) :
    (sosGrouping_insertedRestriction I X hd i).intermediate =
      (sosIndependentHistoryComponentHistory (X i.1)).intermediate := by
  exact (sosGrouping_insertedRestriction I X hd i).intermediateIsPatch.trans
    ((sosGrouping_axisPatch_congr _ _ _ _
      (sosGrouping_insertedRestriction_outer I X hd i)).trans
        (sosIndependentHistoryComponentHistory (X i.1)).intermediateIsPatch.symm)

/-- A local inner label, first inserted and then selected by its exact joint component. -/
noncomputable def sosGrouping_restoredInnerIndex (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) (i : {i // i ∈ I})
    (g : HistoryInnerDefect (sosIndependentHistoryComponentHistory (X i.1))) :
    SosSelectedInnerIndex (sosIndependentInsertedHistory I X hd)
      (fun C => C = sosGrouping_insertedComponent I X hd i) :=
  ⟨sosGrouping_insertedInner I X hd ⟨i, g⟩,
    sosGrouping_insertedComponent_label I X hd i (Sum.inr g)⟩

/-- The double rebase restores each original inner defect, including its supported spin
values; its complement is fixed by the restored local intermediate. -/
theorem sosGrouping_restoredInner_heq (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) (i : {i // i ∈ I})
    (g : HistoryInnerDefect (sosIndependentHistoryComponentHistory (X i.1))) :
    HEq (sosSelectedInnerRebaseIndex (sosIndependentInsertedHistory I X hd)
      (fun C => C = sosGrouping_insertedComponent I X hd i)
      (sosGrouping_restoredInnerIndex I X hd i g)) g.1 := by
  apply sosGrouping_innerDefect_heq_of_supported_values
    (sosGrouping_insertedRestriction_intermediate I X hd i)
  · rfl
  · intro c hc
    rw [sosSelectedInnerRebaseIndex_eq_on_support _ _ _ c hc]
    exact carried_rebase_singleton_eq_on_support g.1 _ c hc

/-- Every selected joint inner index comes from one and only one local inner label. -/
theorem sosGrouping_restoredInnerIndex_surjective (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) (i : {i // i ∈ I}) :
    Function.Surjective (sosGrouping_restoredInnerIndex I X hd i) := by
  intro g
  let e := sosGrouping_insertedLabelEquiv I X hd
  obtain ⟨⟨j, b⟩, he⟩ := e.surjective (Sum.inr g.1)
  cases b with
  | inl a => cases he
  | inr b =>
    have hj := sosGrouping_insertedComponent_label I X hd j (Sum.inr b)
    rw [he] at hj
    have hji := (sosGrouping_insertedComponent_bijective I X hd).1 (hj.symm.trans g.2)
    cases hji
    exact ⟨b, Subtype.ext (Sum.inr.inj he)⟩

/-- Component deletion and independent insertion are inverse on each inserted component
(Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). Both defect families, their states and the intermediate are recovered. -/
theorem sosGrouping_insertedRestriction_eq (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) (i : {i // i ∈ I}) :
    sosGrouping_insertedRestriction I X hd i =
      sosIndependentHistoryComponentHistory (X i.1) := by
  apply sosGrouping_history_ext
  · exact sosGrouping_insertedRestriction_outer I X hd i
  · exact sosGrouping_insertedRestriction_intermediate I X hd i
  · apply sosGrouping_innerFamily_heq_of_stateMatches
      (sosGrouping_insertedRestriction_intermediate I X hd i)
    · intro d hd'
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hd'
      obtain ⟨g₀, rfl⟩ := sosGrouping_restoredInnerIndex_surjective I X hd i g
      exact ⟨g₀.1, g₀.2, sosGrouping_restoredInner_heq I X hd i g₀⟩
    · intro g hg
      let idx := sosGrouping_restoredInnerIndex I X hd i ⟨g, hg⟩
      exact ⟨_, Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩,
        sosGrouping_restoredInner_heq I X hd i ⟨g, hg⟩⟩

end TiltedIsing.Impl.Sos

end
