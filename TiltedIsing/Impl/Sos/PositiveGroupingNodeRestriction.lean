-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosPositiveGrouping
public import TiltedIsing.Impl.Interface.ColumnComponent

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Retaining whole overlap components preserves the inner reference footprint at each
retained defect (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). Both endpoints of every tested face lie in the
two-square neighbourhood on which the intermediate surfaces agree. -/
theorem sosGrouping_selectedInnerFootprint
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : SosSelectedInnerIndex h keep) :
    axisReferenceFootprint 1 (sosSelectedIntermediate h keep)
        (nbhd2 (axisSupportLift 1 (sosSelectedInnerRebaseIndex h keep g).support)) =
      historyInnerFootprint h g.1 := by
  rw [sosSelectedInnerRebaseIndex_support]
  have hl := carried_selected_local_eq h keep g.1 g.2
  ext q
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  constructor
  · rintro ⟨hq, ha, hb⟩
    refine ⟨?_, ha, hb⟩
    simpa only [orientedReferenceFaces, Set.mem_setOf_eq, IsReferencePlaquette,
      hl q.1.1 ha, hl (q.1.1 + TiltedIsing.unitVec q.1.2) hb] using hq
  · rintro ⟨hq, ha, hb⟩
    refine ⟨?_, ha, hb⟩
    simpa only [orientedReferenceFaces, Set.mem_setOf_eq, IsReferencePlaquette,
      hl q.1.1 ha, hl (q.1.1 + TiltedIsing.unitVec q.1.2) hb] using hq

/-- Every creator of a face in a retained inner footprint is retained too: its outer
footprint meets that inner carried footprint (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
theorem sosGrouping_creator_selected
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : SosSelectedInnerIndex h keep) (q : OrientedReferenceFace)
    (hq : q ∈ historyInnerFootprint h g.1)
    (a : HistoryOuterDefect h) (ha : q ∈ axisDefectAddedFaces a.1) :
    a.1 ∈ sosSelectedOuterSubfamily h keep := by
  obtain ⟨r, hr⟩ := historyOuterFootprint_nonempty h a
  have hrg : r ∈ historyCarriedFootprint h g.1 :=
    Set.mem_iUnion₂.mpr ⟨q, hq, Or.inr ⟨a, ha, hr⟩⟩
  have hc := history_same_component_of_common_face h (Sum.inl a) (Sum.inr g.1)
    r hr hrg
  exact Finset.mem_filter.mpr ⟨a.2, ⟨a.2, hc ▸ g.2⟩⟩

/-- Deletion of whole components preserves every carrier in a retained inner footprint.
No new choice of a lift or creating defect is made (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
theorem sosGrouping_selectedFaceCarrier
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : SosSelectedInnerIndex h keep) (q : OrientedReferenceFace)
    (hq : q ∈ historyInnerFootprint h g.1) :
    historyFaceCarrier (sosSelectedTwoStepHistory h keep) q = historyFaceCarrier h q := by
  have hl := carried_selected_local_eq h keep g.1 g.2
  have hface : q ∈ orientedReferenceFaces (sosSelectedIntermediate h keep) ↔
      q ∈ orientedReferenceFaces h.intermediate := by
    simp only [orientedReferenceFaces, Set.mem_setOf_eq, IsReferencePlaquette,
      hl q.1.1 hq.2.1, hl (q.1.1 + TiltedIsing.unitVec q.1.2) hq.2.2]
  ext r
  change (_ ∨ ∃ a : HistoryOuterDefect (sosSelectedTwoStepHistory h keep), _) ↔
    (_ ∨ ∃ a : HistoryOuterDefect h, _)
  constructor
  · rintro (hr | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨hr.1, hface.mp hr.2.1, hr.2.2⟩
    · exact Or.inr ⟨⟨a.1, (Finset.mem_filter.mp a.2).1⟩, ha, hr⟩
  · rintro (hr | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨hr.1, hface.mpr hr.2.1, hr.2.2⟩
    · exact Or.inr ⟨⟨a.1, sosGrouping_creator_selected h keep g q hq a ha⟩, ha, hr⟩

/-- The retained inner index as an actual defect of the selected history. -/
noncomputable def sosGrouping_selectedInner
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : SosSelectedInnerIndex h keep) :
    HistoryInnerDefect (sosSelectedTwoStepHistory h keep) :=
  ⟨sosSelectedInnerRebaseIndex h keep g, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩⟩

/-- The full carried footprint of each retained inner defect is unchanged by whole-component
deletion (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). This is the footprint clause needed for inverse grouping maps. -/
theorem sosGrouping_selectedCarriedFootprint
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : SosSelectedInnerIndex h keep) :
    historyCarriedFootprint (sosSelectedTwoStepHistory h keep)
        (sosGrouping_selectedInner h keep g) = historyCarriedFootprint h g.1 := by
  have hfp : historyInnerFootprint (sosSelectedTwoStepHistory h keep)
      (sosGrouping_selectedInner h keep g) = historyInnerFootprint h g.1 :=
    sosGrouping_selectedInnerFootprint h keep g
  unfold historyCarriedFootprint
  rw [hfp]
  apply Set.iUnion₂_congr
  intro q hq
  exact sosGrouping_selectedFaceCarrier h keep g q hq

end TiltedIsing.Impl.Sos

end
