-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # Reference faces removed by a lower history

The node `prop:interface-positive-budget#removed-faces-in-W`,
the proof of Proposition 3.25 [`prop:interface-positive-budget`]. The proof keeps occupied-side labels,
so that reversal of a face counts as removal of its original orientation.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- A face removed by a separated patch family is removed by one of its
actual defects (the proof of Proposition 3.25 [`prop:interface-positive-budget`]). No connectivity of the support is used. -/
theorem combineAxisDefectFamily_removed_face {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces φ \
      orientedReferenceFaces (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF)) :
    ∃ d ∈ F, q ∈ axisDefectRemovedFaces d := by
  classical
  have hinc : (∃ d ∈ F, axisPlanePoint i q.1.1 ∈ axisSupportLift i d.support) ∨
      (∃ d ∈ F, axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈
        axisSupportLift i d.support) := by
    by_contra hn
    push Not at hn
    have hf := orientedReferenceFaces_mem_congr
      (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) φ q
      (combineAxisDefectFamily_eq_off_support F hF _ hn.1)
      (combineAxisDefectFamily_eq_off_support F hF _ hn.2)
    exact hq.2 (hf.mpr hq.1)
  obtain ⟨d, hd, htouch⟩ : ∃ d ∈ F,
      axisPlanePoint i q.1.1 ∈ axisSupportLift i d.support ∨
      axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈
        axisSupportLift i d.support := by
    rcases hinc with ⟨d, hd, hc⟩ | ⟨d, hd, hc⟩
    · exact ⟨d, hd, Or.inl hc⟩
    · exact ⟨d, hd, Or.inr hc⟩
  refine ⟨d, hd, hq.1, ?_⟩
  intro hdq
  exact hq.2 ((combineAxisDefectFamily_face_congr F hF d hd q htouch).mpr hdq)

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Every face removed from the final reference while forming the lower
SOS output belongs to an assigned footprint of the actual history. -/
theorem history_removed_face_mem_assigned (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces φ.1 \ orientedReferenceFaces h.finalSurface) :
    ∃ d : HistoryDefect h, q ∈ historyAssignedFootprint h d := by
  classical
  by_cases hH : q ∈ orientedReferenceFaces h.intermediate
  · have hr : q ∈ orientedReferenceFaces h.intermediate \
        orientedReferenceFaces
          (combineAxisDefectFamily n Θ₁ Θ₂ 1 h.intermediate h.innerDefects h.innerSeparated) := by
      rw [← h.finalIsPatch]
      exact ⟨hH, hq.2⟩
    obtain ⟨g, hg, hremove⟩ := combineAxisDefectFamily_removed_face
      h.innerDefects h.innerSeparated q hr
    refine ⟨Sum.inr ⟨g, hg⟩, Set.mem_iUnion₂.mpr ⟨q, ?_, ?_⟩⟩
    · exact axisDefectRemovedFaces_subset g hremove
    · rw [historyFaceCarrier_eq_singleton h q ⟨hH, hq.1⟩]
      exact Set.mem_singleton q
  · have hr : q ∈ orientedReferenceFaces φ.1 \
        orientedReferenceFaces
          (combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 h.outerDefects h.outerSeparated) := by
      rw [← h.intermediateIsPatch]
      exact ⟨hq.1, hH⟩
    obtain ⟨a, ha, hremove⟩ := combineAxisDefectFamily_removed_face
      h.outerDefects h.outerSeparated q hr
    exact ⟨Sum.inl ⟨a, ha⟩, axisDefectRemovedFaces_subset a hremove⟩

/-- `prop:interface-positive-budget#removed-faces-in-W`, the proof of Proposition 3.25 [`prop:interface-positive-budget`].
If every lower component footprint is in `W`, every oriented reference
face removed in forming the lower SOS output is in `W`. -/
theorem interfacePositiveBudget_removedFacesInW (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set OrientedReferenceFace)
    (hW : ∀ C : (historyOverlapGraph h).ConnectedComponent, historyFootprint h C ⊆ W) :
    orientedReferenceFaces φ.1 \ orientedReferenceFaces h.finalSurface ⊆ W := by
  intro q hq
  obtain ⟨d, hd⟩ := history_removed_face_mem_assigned h q hq
  apply hW ((historyOverlapGraph h).connectedComponentMk d)
  exact Set.mem_iUnion₂.mpr ⟨d,
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hd⟩

end TiltedIsing.Impl.Interface

/-!
## `prop:interface-positive-budget#removed-faces-in-W`

```lean
theorem interfacePositiveBudget_removedFacesInW (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set OrientedReferenceFace)
    (hW : ∀ C : (historyOverlapGraph h).ConnectedComponent, historyFootprint h C ⊆ W) :
    orientedReferenceFaces φ.1 \ orientedReferenceFaces h.finalSurface ⊆ W
```

* Final monotone reference and its prescribed periods: implicit `n Θ₁ Θ₂ φ hφ`.
* Lower SOS history: `h`, with its actual patch families and SOS output `h.finalSurface`.
* All lower footprints in `W`: exactly `hW`, quantified over all lower overlap components.
* Every oriented reference face removed in forming `S`: the set difference in the conclusion.
* Belongs to `W`: the subset conclusion. There are no constants or extra proof hypotheses.
* Common oriented lifts are used as in Definition 3.14 [`def:history-footprint`]. The proof includes wrapped
  and whole-torus defects; it does not require a connected lift or an injectivity radius.
-/
