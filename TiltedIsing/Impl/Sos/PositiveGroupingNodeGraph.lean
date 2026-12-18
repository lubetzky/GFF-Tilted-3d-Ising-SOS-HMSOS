-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeRestriction
public import TiltedIsing.Impl.Sos.PositiveExpansionCoefficients

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Actual retained defect labels before their inner references are rebased (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
abbrev SosGroupingSelectedIndex (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :=
  {d : HistoryDefect h // keep ((historyOverlapGraph h).connectedComponentMk d)}

/-- Insert each selected label into the recomputed history. Outer defects are unchanged;
inner defects use the canonical support-preserving rebase. -/
noncomputable def sosGrouping_selectedDefectMap
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    SosGroupingSelectedIndex h keep → HistoryDefect (sosSelectedTwoStepHistory h keep)
  | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a.1, Finset.mem_filter.mpr ⟨a.2, ⟨a.2, ha⟩⟩⟩
  | ⟨Sum.inr g, hg⟩ => Sum.inr (sosGrouping_selectedInner h keep ⟨g, hg⟩)

/-- No retained defect label is lost or duplicated in the deletion construction. -/
theorem sosGrouping_selectedDefectMap_bijective
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    Function.Bijective (sosGrouping_selectedDefectMap h keep) := by
  constructor
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have he := congrArg (fun x : HistoryOuterDefect (sosSelectedTwoStepHistory h keep) =>
          x.1) (Sum.inl.inj hab)
        exact Subtype.ext (congrArg Sum.inl (Subtype.ext he))
      | inr b => cases hab
    | inr a =>
      cases b with
      | inl b => cases hab
      | inr b =>
        have he := sosSelectedInnerRebaseIndex_injective h keep
          (congrArg Subtype.val (Sum.inr.inj hab))
        exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val he))
  · intro d
    cases d with
    | inl a =>
      obtain ⟨ha, ha', hk⟩ := Finset.mem_filter.mp a.2
      exact ⟨⟨Sum.inl ⟨a.1, ha⟩, hk⟩, rfl⟩
    | inr g =>
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp g.2
      exact ⟨⟨Sum.inr a.1, a.2⟩, congrArg Sum.inr (Subtype.ext ha)⟩

/-- Canonical equivalence of retained labels and the actual labels after deletion. -/
noncomputable def sosGrouping_selectedDefectEquiv
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    SosGroupingSelectedIndex h keep ≃ HistoryDefect (sosSelectedTwoStepHistory h keep) :=
  Equiv.ofBijective _ (sosGrouping_selectedDefectMap_bijective h keep)

/-- The equivalence retains every assigned reference footprint, including carried inner
footprints (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
theorem sosGrouping_selectedDefectEquiv_footprint
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (d : SosGroupingSelectedIndex h keep) :
    historyAssignedFootprint (sosSelectedTwoStepHistory h keep)
        (sosGrouping_selectedDefectEquiv h keep d) = historyAssignedFootprint h d.1 := by
  rcases d with ⟨a | g, hd⟩
  · rfl
  · exact sosGrouping_selectedCarriedFootprint h keep ⟨g, hd⟩

/-- Whole-component deletion gives exactly the induced overlap graph on retained labels.
This establishes the combinatorial part of the unique grouping in Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]. -/
noncomputable def sosGrouping_selectedGraphIso
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    ((historyOverlapGraph h).induce
      {d | keep ((historyOverlapGraph h).connectedComponentMk d)}) ≃g
      historyOverlapGraph (sosSelectedTwoStepHistory h keep) where
  toEquiv := sosGrouping_selectedDefectEquiv h keep
  map_rel_iff' := by
    intro a b
    change (_ ≠ _ ∧ _) ↔ (a.1 ≠ b.1 ∧ _)
    rw [sosGrouping_selectedDefectEquiv_footprint,
      sosGrouping_selectedDefectEquiv_footprint]
    have he : sosGrouping_selectedDefectEquiv h keep a =
        sosGrouping_selectedDefectEquiv h keep b ↔ a.1 = b.1 :=
      (sosGrouping_selectedDefectEquiv h keep).injective.eq_iff.trans Subtype.ext_iff
    exact and_congr (not_congr he) Iff.rfl

/-- Isolating a single actual component gives a connected nonempty history. -/
theorem sosGrouping_singleComponent_connected
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    (historyOverlapGraph (sosSelectedTwoStepHistory h (fun D => D = C))).Connected := by
  apply (sosGrouping_selectedGraphIso h (fun D => D = C)).connected_iff.mp
  exact C.connected_toSimpleGraph

end TiltedIsing.Impl.Sos

end
