-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ColumnCarrierNode
import TiltedIsing.Impl.Sos.PositiveGroupingNodeStateExt

/-! # Isolation inside a retained enlarged SOS history -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Deleting other whole base components commutes with isolating one
retained base component. Both actual defect families agree, including
the inner family rebased to the resulting intermediate surface. -/
theorem sosSelectedHistory_componentHistory_eq
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C}) :
    (sosGrouping_componentHistory (sosSelectedTwoStepHistory h keep)
        (sosColumnCarrier_selectedBaseComponentEquiv h keep C)).1 =
      (sosGrouping_componentHistory h C.1).1 := by
  let h' := sosSelectedTwoStepHistory h keep
  let D := sosColumnCarrier_selectedBaseComponentEquiv h keep C
  let kC := fun E => E = C.1
  let kD := fun E => E = D
  let U := sosSelectedTwoStepHistory h' kD
  let V := sosSelectedTwoStepHistory h kC
  let e := sosGrouping_selectedDefectEquiv h keep
  have hret (d : HistoryDefect h) (hd : d ∈ C.1.supp) :
      keep ((historyOverlapGraph h).connectedComponentMk d) := by
    rw [(C.1.mem_supp_iff d).mp hd]
    exact C.2
  have hmem (d : SosGroupingSelectedIndex h keep) :
      e d ∈ D.supp ↔ d.1 ∈ C.1.supp := by
    constructor
    · intro hd
      have hh := sosColumnCarrier_selectedBaseComponentEquiv_mem_back h keep C (e d) hd
      change (e.symm (e d)).1 ∈ C.1.supp at hh
      simpa only [e.symm_apply_apply] using hh
    · intro hd
      exact sosColumnCarrier_selectedBaseComponentEquiv_mem h keep C d.1 hd
  have houter : U.outerDefects = V.outerDefects := by
    change sosSelectedOuterSubfamily h' kD = sosSelectedOuterSubfamily h kC
    ext a
    simp only [sosSelectedOuterSubfamily, Finset.mem_filter]
    constructor
    · rintro ⟨ha, _, haD⟩
      have ha₀ : a ∈ sosSelectedOuterSubfamily h keep := ha
      simp only [sosSelectedOuterSubfamily, Finset.mem_filter] at ha₀
      obtain ⟨haOrig, _, haKeep⟩ := ha₀
      let d : SosGroupingSelectedIndex h keep := ⟨.inl ⟨a, haOrig⟩, haKeep⟩
      have hdD : e d ∈ D.supp :=
        (D.mem_supp_iff _).mpr haD
      exact ⟨haOrig, haOrig, (C.1.mem_supp_iff _).mp ((hmem d).mp hdD)⟩
    · rintro ⟨ha, _, haC⟩
      have hstay : keep ((historyOverlapGraph h).connectedComponentMk (.inl ⟨a, ha⟩)) :=
        hret _ ((C.1.mem_supp_iff _).mpr haC)
      have ha' : a ∈ h'.outerDefects := by
        change a ∈ sosSelectedOuterSubfamily h keep
        simp only [sosSelectedOuterSubfamily, Finset.mem_filter]
        exact ⟨ha, ha, hstay⟩
      let d : SosGroupingSelectedIndex h keep := ⟨.inl ⟨a, ha⟩, hstay⟩
      have hdD := (hmem d).mpr ((C.1.mem_supp_iff _).mpr haC)
      exact ⟨ha', ha', (D.mem_supp_iff _).mp hdD⟩
  have hH : U.intermediate = V.intermediate := U.intermediateIsPatch.trans
    ((sosGrouping_axisPatch_congr _ _ _ _ houter).trans V.intermediateIsPatch.symm)
  have hstates (a : SosSelectedInnerIndex h keep)
      (ha : a.1.1.support = (sosGrouping_selectedInner h keep a).1.support)
      (haC : Sum.inr a.1 ∈ C.1.supp) :
      let aC : SosSelectedInnerIndex h kC := ⟨a.1,(C.1.mem_supp_iff _).mp haC⟩
      let u := sosGrouping_selectedInner h keep a
      let uD : SosSelectedInnerIndex h' kD :=
        ⟨u, (D.mem_supp_iff _).mp ((hmem ⟨.inr a.1, a.2⟩).mpr haC)⟩
      HEq (sosSelectedInnerRebaseIndex h' kD uD) (sosSelectedInnerRebaseIndex h kC aC) := by
    intro aC u uD
    apply sosGrouping_innerDefect_heq_of_supported_values hH _ _ ha.symm
    intro c hc
    exact (sosSelectedInnerRebaseIndex_eq_on_support h' kD uD c hc).trans
      ((sosSelectedInnerRebaseIndex_eq_on_support h keep a c (ha.symm ▸ hc)).trans
        (sosSelectedInnerRebaseIndex_eq_on_support h kC aC c (ha.symm ▸ hc)).symm)
  change U = V
  apply sosGrouping_history_ext U V houter hH
  apply sosGrouping_innerFamily_heq_of_stateMatches hH
  · intro x hx
    change x ∈ sosSelectedRebasedInnerFamily h' kD at hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    have hu : u.1.1 ∈ sosSelectedRebasedInnerFamily h keep := u.1.2
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hu
    have hu' : sosGrouping_selectedInner h keep a = u.1 := Subtype.ext ha
    have haD : e ⟨.inr a.1, a.2⟩ ∈ D.supp := by
      change Sum.inr (sosGrouping_selectedInner h keep a) ∈ D.supp
      rw [hu']
      exact (D.mem_supp_iff _).mpr u.2
    have haC := (hmem ⟨.inr a.1, a.2⟩).mp haD
    let aC : SosSelectedInnerIndex h kC := ⟨a.1,(C.1.mem_supp_iff _).mp haC⟩
    refine ⟨sosSelectedInnerRebaseIndex h kC aC, Finset.mem_image.mpr ⟨aC, Finset.mem_univ _, rfl⟩, ?_⟩
    have he : (⟨sosGrouping_selectedInner h keep a,
        (D.mem_supp_iff _).mp haD⟩ : SosSelectedInnerIndex h' kD) = u := Subtype.ext hu'
    have hs := hstates a rfl haC
    dsimp only at hs
    rwa [he] at hs
  · intro x hx
    change x ∈ sosSelectedRebasedInnerFamily h kC at hx
    obtain ⟨aC, _, rfl⟩ := Finset.mem_image.mp hx
    have haC : Sum.inr aC.1 ∈ C.1.supp := (C.1.mem_supp_iff _).mpr aC.2
    let a : SosSelectedInnerIndex h keep := ⟨aC.1, hret _ haC⟩
    let uD : SosSelectedInnerIndex h' kD :=
      ⟨sosGrouping_selectedInner h keep a,
        (D.mem_supp_iff _).mp ((hmem ⟨.inr a.1, a.2⟩).mpr haC)⟩
    refine ⟨sosSelectedInnerRebaseIndex h' kD uD,
      Finset.mem_image.mpr ⟨uD, Finset.mem_univ _, rfl⟩, ?_⟩
    exact hstates a rfl haC

end
end TiltedIsing.Impl.Transfer
end
