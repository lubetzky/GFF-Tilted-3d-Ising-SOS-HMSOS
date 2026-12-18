-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CarriedInsertionTheorem
public import TiltedIsing.Impl.Interface.CarriedFootprintConnected
public import TiltedIsing.Impl.Interface.HistoryTriangleSupport

/-! # Carried footprints and independent history components

The three source assertions are assembled from connectedness of assigned and component
footprints, disjoint triangle supports, whole-component deletion, and insertion with additive
excess (the proof of Lemma 3.16 [`lem:sos-carried-components`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- **Statement — `lem:sos-carried-components`** (the proof of Lemma 3.16 [`lem:sos-carried-components`]).

Lean statement:

```lean
theorem sosCarriedComponents (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ((∀ a : HistoryOuterDefect h,
        (historyOuterFootprint h a).Nonempty ∧
          ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
            (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
              historyOuterFootprint h a)).Connected) ∧
      (∀ g : HistoryInnerDefect h,
        (historyCarriedFootprint h g).Nonempty ∧
          ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
            (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
              historyCarriedFootprint h g)).Connected) ∧
      (∀ C : (historyOverlapGraph h).ConnectedComponent,
        (historyFootprint h C).Nonempty ∧
          ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
            (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
              historyFootprint h C)).Connected)) ∧
    (∀ C D : (historyOverlapGraph h).ConnectedComponent, C ≠ D →
      Disjoint (projectedFootprintTriangleSupport (historyFootprint h C))
        (projectedFootprintTriangleSupport (historyFootprint h D))) ∧
    (∀ keep : (historyOverlapGraph h).ConnectedComponent → Prop,
      ∃ h' : twoStepHistory n Θ₁ Θ₂ φ hφ,
        h'.outerDefects = sosSelectedOuterSubfamily h keep ∧
        h'.intermediate = sosSelectedIntermediate h keep ∧
        HEq h'.innerDefects (sosSelectedRebasedInnerFamily h keep) ∧
        h'.finalSurface = sosSelectedFinal h keep ∧
        (∀ g : SosSelectedInnerIndex h keep,
          (TiltedIsing.isingEnergy n
              (sosSelectedInnerRebaseIndex h keep g).configuration : ℤ) -
              TiltedIsing.isingEnergy n (sosSelectedIntermediate h keep) =
            (TiltedIsing.isingEnergy n g.1.val.configuration : ℤ) -
              TiltedIsing.isingEnergy n h.intermediate) ∧
        twoStepHistory.excess h' =
          (∑ d ∈ sosSelectedOuterSubfamily h keep,
            ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
              TiltedIsing.isingEnergy n φ.1)) +
          ∑ d ∈ sosSelectedInnerSubfamily h keep,
            ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
              TiltedIsing.isingEnergy n h.intermediate)) ∧
    (∀ {ι : Type*} (I : Finset ι)
        (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ),
      (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (sosIndependentHistoryComponentFootprint (X i))
          (sosIndependentHistoryComponentFootprint (X j))) →
      ∃ h' : twoStepHistory n Θ₁ Θ₂ φ hφ,
        h' = sosIndependentInsertedHistory I X hdisj ∧
        h'.outerDefects = sosIndependentOuterFamily I X ∧
        h'.intermediate = sosIndependentIntermediate I X hdisj ∧
        HEq h'.innerDefects
          (sosIndependentRebasedInnerFamily I X hdisj
            (sosIndependentInsertedHistory I X hdisj).intermediatePeriodic
            (sosIndependentInsertedHistory I X hdisj).intermediateHmsos) ∧
        h'.finalSurface = combineAxisDefectFamily n Θ₁ Θ₂ 1
          h'.intermediate h'.innerDefects h'.innerSeparated ∧
        twoStepHistory.excess h' = ∑ i ∈ I,
          (sosIndependentHistoryComponentHistory (X i)).excess)
```
-/
theorem sosCarriedComponents (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ((∀ a : HistoryOuterDefect h,
        (historyOuterFootprint h a).Nonempty ∧
          ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
            (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
              historyOuterFootprint h a)).Connected) ∧
      (∀ g : HistoryInnerDefect h,
        (historyCarriedFootprint h g).Nonempty ∧
          ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
            (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
              historyCarriedFootprint h g)).Connected) ∧
      (∀ C : (historyOverlapGraph h).ConnectedComponent,
        (historyFootprint h C).Nonempty ∧
          ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
            (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
              historyFootprint h C)).Connected)) ∧
    (∀ C D : (historyOverlapGraph h).ConnectedComponent, C ≠ D →
      Disjoint (projectedFootprintTriangleSupport (historyFootprint h C))
        (projectedFootprintTriangleSupport (historyFootprint h D))) ∧
    (∀ keep : (historyOverlapGraph h).ConnectedComponent → Prop,
      ∃ h' : twoStepHistory n Θ₁ Θ₂ φ hφ,
        h'.outerDefects = sosSelectedOuterSubfamily h keep ∧
        h'.intermediate = sosSelectedIntermediate h keep ∧
        HEq h'.innerDefects (sosSelectedRebasedInnerFamily h keep) ∧
        h'.finalSurface = sosSelectedFinal h keep ∧
        (∀ g : SosSelectedInnerIndex h keep,
          (TiltedIsing.isingEnergy n
              (sosSelectedInnerRebaseIndex h keep g).configuration : ℤ) -
              TiltedIsing.isingEnergy n (sosSelectedIntermediate h keep) =
            (TiltedIsing.isingEnergy n g.1.val.configuration : ℤ) -
              TiltedIsing.isingEnergy n h.intermediate) ∧
        twoStepHistory.excess h' =
          (∑ d ∈ sosSelectedOuterSubfamily h keep,
            ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
              TiltedIsing.isingEnergy n φ.1)) +
          ∑ d ∈ sosSelectedInnerSubfamily h keep,
            ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
              TiltedIsing.isingEnergy n h.intermediate)) ∧
    (∀ {ι : Type*} (I : Finset ι)
        (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ),
      (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (sosIndependentHistoryComponentFootprint (X i))
          (sosIndependentHistoryComponentFootprint (X j))) →
      ∃ h' : twoStepHistory n Θ₁ Θ₂ φ hφ,
        h' = sosIndependentInsertedHistory I X hdisj ∧
        h'.outerDefects = sosIndependentOuterFamily I X ∧
        h'.intermediate = sosIndependentIntermediate I X hdisj ∧
        HEq h'.innerDefects
          (sosIndependentRebasedInnerFamily I X hdisj
            (sosIndependentInsertedHistory I X hdisj).intermediatePeriodic
            (sosIndependentInsertedHistory I X hdisj).intermediateHmsos) ∧
        h'.finalSurface = combineAxisDefectFamily n Θ₁ Θ₂ 1
          h'.intermediate h'.innerDefects h'.innerSeparated ∧
        twoStepHistory.excess h' = ∑ i ∈ I,
          (sosIndependentHistoryComponentHistory (X i)).excess) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Interface.sosCarriedConnected h with ⟨houter, hinner, hcomponent⟩
    refine ⟨houter, ?_, hcomponent⟩
    intro g
    exact hinner g |>.2.2
  · intro C D hne
    exact Interface.sosCarriedComponents_triangleSupportDisjoint h C D hne
  · intro keep
    exact sosCarriedDeletion h keep
  · intro ι I X hdisj
    exact sosCarriedInsertion I X hdisj

/-!
## Source clause mapping

* Source history hypothesis: `h`, with implicit periodic monotone reference `φ`.
* Every assigned and component footprint quantifier: the first grouped clause quantifies over all outer
  defects, inner defects, and history components; the assigned inner footprint is
  `historyCarriedFootprint`, and each stated footprint is nonempty and connected in the induced
  physical periodic quotient graph.
* Distinct history components quantifier: `C D` with `C ≠ D`; their projected triangle supports are disjoint.
* Whole-component deletion quantifier: `keep` selects any collection of overlap components; `h'` preserves
  the retained outer family, intermediate, inner family, final surface, isolated inner excesses,
  and total retained excess exactly as written.
* Independent insertion quantifier: `I` and `X` are any finite family of admissible components.
* Independent insertion hypothesis: `hdisj` gives pairwise disjoint reference footprints.
* Insertion conclusion: `h'` is an admissible combined history whose total excess is the sum of the component excesses.
* Periodic quotient and noncontractible supports: all footprint and triangle clauses use the
  source's actual periodic quotient carriers, without contractibility assumptions.
-/

end TiltedIsing.Impl.Sos

end
