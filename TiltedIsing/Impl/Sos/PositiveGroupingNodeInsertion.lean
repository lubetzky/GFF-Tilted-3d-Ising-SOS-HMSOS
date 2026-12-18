-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodePatterns

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- An outer subfamily has exactly the same carrier on every face retained by both
intermediates. A new face has the same unique creating defect in the two histories. -/
theorem sosGrouping_faceCarrier_eq_of_outerSubset
    (h k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hsub : k.outerDefects ⊆ h.outerDefects) (q : OrientedReferenceFace)
    (hqh : q ∈ orientedReferenceFaces h.intermediate)
    (hqk : q ∈ orientedReferenceFaces k.intermediate) :
    historyFaceCarrier h q = historyFaceCarrier k q := by
  by_cases hqφ : q ∈ orientedReferenceFaces φ.1
  · rw [historyFaceCarrier_eq_singleton h q ⟨hqh, hqφ⟩,
      historyFaceCarrier_eq_singleton k q ⟨hqk, hqφ⟩]
  · obtain ⟨a, ha, -⟩ := history_unique_creator k q ⟨hqk, hqφ⟩
    let b : HistoryOuterDefect h := ⟨a.1, hsub a.2⟩
    rw [historyFaceCarrier_eq_outerFootprint h q ⟨hqh, hqφ⟩ b ha,
      historyFaceCarrier_eq_outerFootprint k q ⟨hqk, hqφ⟩ a ha]
    rfl

variable {ι : Type*}

/-- Canonical retained-inner label in the inserted history of independent components. -/
noncomputable def sosGrouping_insertedInner (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (g : SosIndependentInnerIndex I X) :
    HistoryInnerDefect (sosIndependentInsertedHistory I X hd) :=
  ⟨sosIndependentRebasedInnerDefect I X hd
      (Classical.choose (sosIndependentOuterFamily_intermediate I X hd))
      (Classical.choose_spec (sosIndependentOuterFamily_intermediate I X hd)).1 g,
    Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩⟩

/-- The dot-and-wall footprint of an inserted inner defect is exactly its local footprint:
the global intermediate agrees on its entire two-square neighbourhood. -/
theorem sosGrouping_insertedInnerFootprint (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (g : SosIndependentInnerIndex I X) :
    historyInnerFootprint (sosIndependentInsertedHistory I X hd)
        (sosGrouping_insertedInner I X hd g) =
      historyInnerFootprint (sosIndependentHistoryComponentHistory (X g.1.1)) g.2 := by
  have hl := sosIndependentIntermediate_eq_on_componentInnerNeighborhood I X hd
    g.1.1 g.1.2 g.2
  change axisReferenceFootprint 1 (sosIndependentIntermediate I X hd)
      (nbhd2 (axisSupportLift 1 g.2.1.support)) = _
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

/-- Independent insertion preserves every carried inner footprint exactly, so it preserves
all overlap tests inside a component and introduces none between disjoint components. -/
theorem sosGrouping_insertedCarriedFootprint (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (g : SosIndependentInnerIndex I X) :
    historyCarriedFootprint (sosIndependentInsertedHistory I X hd)
        (sosGrouping_insertedInner I X hd g) =
      historyCarriedFootprint (sosIndependentHistoryComponentHistory (X g.1.1)) g.2 := by
  have hfp := sosGrouping_insertedInnerFootprint I X hd g
  unfold historyCarriedFootprint
  rw [hfp]
  apply Set.iUnion₂_congr
  intro q hq
  apply sosGrouping_faceCarrier_eq_of_outerSubset
  · intro d hd'
    exact Finset.mem_biUnion.mpr ⟨g.1.1, g.1.2, hd'⟩
  · have hq' : q ∈ historyInnerFootprint (sosIndependentInsertedHistory I X hd)
        (sosGrouping_insertedInner I X hd g) := hfp.symm ▸ hq
    exact hq'.1
  · exact hq.1

end TiltedIsing.Impl.Sos

end
