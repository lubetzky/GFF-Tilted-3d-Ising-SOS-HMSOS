-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeGraph

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The complete carried footprint of one overlap component, in the reference dot/arrow
carrier used by the positive coefficients (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
noncomputable def sosGrouping_componentFootprint
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) : Set (SosExpansionPlaquette φ hφ) :=
  ⋃ d ∈ C.supp,
    (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ)).symm ''
        sosOuterPhysicalFootprintOrbits (historyAssignedFootprint h d)
          (historyAssignedFootprint_subset h d)

/-- Isolating a component retains exactly its reference footprint, not merely a subset. -/
theorem sosGrouping_singleComponent_footprint
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosExpansionHistoryFootprint (sosSelectedTwoStepHistory h (fun D => D = C)) =
      sosGrouping_componentFootprint h C := by
  let e := sosGrouping_selectedDefectEquiv h (fun D => D = C)
  ext q
  simp only [sosExpansionHistoryFootprint, sosGrouping_componentFootprint,
    Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨a, rfl⟩ := e.surjective d
    refine ⟨a.1, (SimpleGraph.ConnectedComponent.mem_supp_iff C a.1).mpr a.2, ?_⟩
    rcases hd with ⟨x, ⟨r, hr, hxr⟩, hxq⟩
    refine ⟨x, ⟨r, ?_, hxr⟩, hxq⟩
    exact (sosGrouping_selectedDefectEquiv_footprint h (fun D => D = C) a) ▸ hr
  · rintro ⟨d, hd, hq⟩
    let a : SosGroupingSelectedIndex h (fun D => D = C) :=
      ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff C d).mp hd⟩
    refine ⟨e a, ?_⟩
    rcases hq with ⟨x, ⟨r, hr, hxr⟩, hxq⟩
    refine ⟨x, ⟨r, ?_, hxr⟩, hxq⟩
    exact (sosGrouping_selectedDefectEquiv_footprint h (fun D => D = C) a).symm ▸ hr

/-- The actual isolated one-component history indexed by its exact footprint. -/
noncomputable def sosGrouping_componentHistory
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    SosExpansionComponentHistory (sosGrouping_componentFootprint h C) :=
  ⟨sosSelectedTwoStepHistory h (fun D => D = C),
    sosGrouping_singleComponent_connected h C, sosGrouping_singleComponent_footprint h C⟩

/-- Canonical deletion preserves the excess assigned to each retained defect. -/
theorem sosGrouping_selectedMember_excess
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (a : SosGroupingSelectedIndex h keep) :
    sosHistoryMemberExcess (sosSelectedTwoStepHistory h keep)
        (sosGrouping_selectedDefectEquiv h keep a) = sosHistoryMemberExcess h a.1 := by
  rcases a with ⟨d | g, ha⟩
  · rfl
  · change (axisTorusDefectExcess (sosSelectedInnerRebaseIndex h keep ⟨g, ha⟩) : ℝ) =
      (axisTorusDefectExcess g.1 : ℝ)
    rw [axisTorusDefectExcess_eq, axisTorusDefectExcess_eq]
    exact_mod_cast sosSelectedInnerRebaseIndex_excess h keep ⟨g, ha⟩

/-- The isolated one-component history has exactly the original component excess. -/
theorem sosGrouping_componentHistory_excess
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    (sosGrouping_componentHistory h C).1.excess = sosComponentTotalExcess h C := by
  let keep := fun D => D = C
  let h' := sosSelectedTwoStepHistory h keep
  let e := sosGrouping_selectedDefectEquiv h keep
  have hsum (k : twoStepHistory n Θ₁ Θ₂ φ hφ) :
      k.excess = ∑ d : HistoryDefect k, sosHistoryMemberExcess k d := by
    rw [← sosExpansionHistoryExcessNat_eq]
    simp [sosExpansionHistoryExcessNat, Nat.cast_sum, sosHistoryMemberExcess]
  change h'.excess = _
  rw [hsum, sosComponentTotalExcess_eq_sum_memberExcess]
  calc
    (∑ d : HistoryDefect h', sosHistoryMemberExcess h' d) =
        ∑ a : SosGroupingSelectedIndex h keep, sosHistoryMemberExcess h' (e a) :=
      (e.sum_comp _).symm
    _ = ∑ a : SosGroupingSelectedIndex h keep, sosHistoryMemberExcess h a.1 := by
      apply Finset.sum_congr rfl
      intro a ha
      exact sosGrouping_selectedMember_excess h keep a
    _ = sosComponentMemberExcessSum h C := by
      unfold sosComponentMemberExcessSum
      rw [← Finset.sum_subtype (Finset.univ.filter
        (fun d : HistoryDefect h => keep ((historyOverlapGraph h).connectedComponentMk d)))
        (by simp) (fun d => sosHistoryMemberExcess h d), Finset.sum_filter]
      simp only [keep, SimpleGraph.ConnectedComponent.mem_supp_iff]

/-- Exact factorization into the canonical isolated component-history weights
(Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). The index is the source overlap graph, without redundant host histories. -/
theorem sosGrouping_historyWeight_eq_isolatedComponents
    (t : ℝ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ENNReal.ofReal (Real.exp (-t * h.excess)) =
      ∏ C : (historyOverlapGraph h).ConnectedComponent,
        ENNReal.ofReal (Real.exp (-t * (sosGrouping_componentHistory h C).1.excess)) := by
  simp_rw [sosGrouping_componentHistory_excess]
  exact sosPositiveHistoryWeight_eq_components t h

/-- Every original defect occurs in exactly one canonical isolated component, with its
support and carried footprint retained by the equivalence (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
noncomputable def sosGrouping_componentLabelEquiv
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (Σ C : (historyOverlapGraph h).ConnectedComponent,
      HistoryDefect (sosGrouping_componentHistory h C).1) ≃ HistoryDefect h := by
  let f : (Σ C : (historyOverlapGraph h).ConnectedComponent,
      HistoryDefect (sosGrouping_componentHistory h C).1) → HistoryDefect h := fun p =>
    ((sosGrouping_selectedDefectEquiv h (fun D => D = p.1)).symm p.2).1
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨C, a⟩ ⟨D, b⟩ hab
    have ha := ((sosGrouping_selectedDefectEquiv h (fun E => E = C)).symm a).2
    have hb := ((sosGrouping_selectedDefectEquiv h (fun E => E = D)).symm b).2
    have hCD : C = D := ha.symm.trans ((congrArg
      (historyOverlapGraph h).connectedComponentMk hab).trans hb)
    subst D
    have he : (sosGrouping_selectedDefectEquiv h (fun E => E = C)).symm a =
        (sosGrouping_selectedDefectEquiv h (fun E => E = C)).symm b := Subtype.ext hab
    have he' := (sosGrouping_selectedDefectEquiv h (fun E => E = C)).symm.injective he
    subst b
    rfl
  · intro d
    let C := (historyOverlapGraph h).connectedComponentMk d
    refine ⟨⟨C, sosGrouping_selectedDefectEquiv h (fun E => E = C) ⟨d, rfl⟩⟩, ?_⟩
    simp [f]

/-- The footprint union is exactly preserved by decomposition into the canonical isolated
components (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
theorem sosGrouping_componentFootprint_union
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (⋃ C, sosGrouping_componentFootprint h C) = sosExpansionHistoryFootprint h := by
  ext q
  simp only [sosGrouping_componentFootprint, sosExpansionHistoryFootprint,
    Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨C, d, hd, hq⟩
    exact ⟨d, hq⟩
  · rintro ⟨d, hq⟩
    exact ⟨(historyOverlapGraph h).connectedComponentMk d, d,
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩

end TiltedIsing.Impl.Sos

end
