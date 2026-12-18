-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeConnectedIsolation

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {ι : Type*}

/-- The entire common-lift footprint of an isolated component is precisely the union of
its retained assigned footprints. -/
theorem sosGrouping_singleComponent_rawFootprint
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    (⋃ d : HistoryDefect (sosSelectedTwoStepHistory h (fun D => D = C)),
      historyAssignedFootprint (sosSelectedTwoStepHistory h (fun D => D = C)) d) =
      Interface.historyFootprint h C := by
  let e := sosGrouping_selectedDefectEquiv h (fun D => D = C)
  ext r
  constructor
  · intro hr
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hr
    obtain ⟨a, rfl⟩ := e.surjective d
    refine Set.mem_iUnion₂.mpr ⟨a.1,
      (SimpleGraph.ConnectedComponent.mem_supp_iff C a.1).mpr a.2, ?_⟩
    exact (sosGrouping_selectedDefectEquiv_footprint h (fun D => D = C) a) ▸ hd
  · intro hr
    obtain ⟨d, hd, hr⟩ := Set.mem_iUnion₂.mp hr
    let a : SosGroupingSelectedIndex h (fun D => D = C) :=
      ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff C d).mp hd⟩
    exact Set.mem_iUnion.mpr ⟨e a,
      (sosGrouping_selectedDefectEquiv_footprint h (fun D => D = C) a).symm ▸ hr⟩

/-- The joint overlap component belonging to one input has exactly that input's original
physical reference footprint. This identifies component labels as well as their states. -/
theorem sosGrouping_insertedComponent_rawFootprint (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) (i : {i // i ∈ I}) :
    Interface.historyFootprint (sosIndependentInsertedHistory I X hd)
        (sosGrouping_insertedComponent I X hd i) =
      sosIndependentHistoryComponentFootprint (X i.1) := by
  let H := sosIndependentInsertedHistory I X hd
  let e := sosGrouping_insertedLabelEquiv I X hd
  change Interface.historyFootprint H (sosGrouping_insertedComponent I X hd i) =
    Interface.historyFootprint (X i.1).history (X i.1).component
  rw [← sosGrouping_singleComponent_rawFootprint (X i.1).history (X i.1).component]
  ext r
  constructor
  · intro hr
    obtain ⟨d, hdC, hr⟩ := Set.mem_iUnion₂.mp hr
    let a := e.symm d
    have hround : e a = d := e.apply_symm_apply d
    have hcomp := sosGrouping_insertedComponent_label I X hd a.1 a.2
    rw [hround] at hcomp
    have hai := (sosGrouping_insertedComponent_bijective I X hd).1
      (hcomp.symm.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff _ d).mp hdC))
    rcases a with ⟨j, b⟩
    dsimp only at hai
    cases hai
    refine Set.mem_iUnion.mpr ⟨b, ?_⟩
    have hf := sosGrouping_insertedLabelEquiv_footprint I X hd ⟨i, b⟩
    rw [hround] at hf
    exact hf ▸ hr
  · intro hr
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hr
    refine Set.mem_iUnion₂.mpr ⟨e ⟨i, b⟩,
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
        (sosGrouping_insertedComponent_label I X hd i b), ?_⟩
    exact (sosGrouping_insertedLabelEquiv_footprint I X hd ⟨i, b⟩).symm ▸ hb

/-- The same exact footprint identity in the source coefficient's reference-plaquette
carrier. Together with state recovery this is the inverse grouping statement. -/
theorem sosGrouping_insertedComponent_quotientFootprint (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) (i : {i // i ∈ I}) :
    sosGrouping_componentFootprint (sosIndependentInsertedHistory I X hd)
        (sosGrouping_insertedComponent I X hd i) =
      sosExpansionHistoryFootprint (sosIndependentHistoryComponentHistory (X i.1)) := by
  change _ = sosExpansionHistoryFootprint
    (sosSelectedTwoStepHistory (X i.1).history (fun C => C = (X i.1).component))
  rw [sosGrouping_singleComponent_footprint]
  have hf := sosGrouping_insertedComponent_rawFootprint I X hd i
  change Interface.historyFootprint (sosIndependentInsertedHistory I X hd)
    (sosGrouping_insertedComponent I X hd i) =
      Interface.historyFootprint (X i.1).history (X i.1).component at hf
  simp only [sosGrouping_componentFootprint_eq_physical]
  congr 1
  ext q
  simp only [sosOuterPhysicalFootprintOrbits, hf]

end TiltedIsing.Impl.Sos

end
