-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletion
public import TiltedIsing.Impl.Interface.ColumnAnchoring
public import TiltedIsing.Impl.Sos.PositiveGroupingNodeConnectedIsolation
public import TiltedIsing.Impl.Sos.PositiveGroupingNodeFootprintInverse
public import TiltedIsing.Impl.Sos.SosPositiveLocalityEquiv
public import TiltedIsing.Impl.Sos.CarriedInsertionSpec
public import TiltedIsing.Impl.Sos.CarriedComponents

/-! # Local transport of the lower SOS components in an interface component

This layer reuses the component transport from `st:sos-positive-locality` and then inserts the
transported lower components with their original common-lift footprints
(the proof of Lemma 3.24 [`lem:interface-components`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The history transport is assembled with the locality final patch as its actual final surface. -/
theorem interfaceComponents_localityTransportHistoryFinal
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
      X P hfoot hψP).finalSurface =
        sosPositiveLocality_finalSurface (hφ := hφ) (hψ := hψ)
          X P hfoot hψP := by
  rfl

/-- The selected history's actual final surface is the patch of its retained inner defects.
This packages the final clause of the carried deletion construction for later local use. -/
theorem interfaceComponents_selectedHistoryFinal
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    (sosSelectedTwoStepHistory h keep).finalSurface = sosSelectedFinal h keep := by
  let h' := sosSelectedTwoStepHistory h keep
  have hfinal : h'.finalSurface = sosSelectedFinal h keep := by
    change combineAxisDefectFamily n Θ₁ Θ₂ 1
      (sosSelectedIntermediate h keep)
      (sosSelectedRebasedInnerFamily h keep)
      (sosSelectedRebasedInnerFamily_separated h keep) = sosSelectedFinal h keep
    exact sosSelectedRebasedInnerFamily_patch_eq h keep
  exact hfinal

/-- If no history defect changes a physical column, both lower stages retain their reference
states on that column. -/
theorem interfaceComponents_historyFinal_eq_reference_of_noColumnChange
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square)
    (hno : ∀ d : HistoryDefect h, ¬ historyDefectChangesColumn h z d) :
    ∀ k : ℤ, h.finalSurface (z.1, z.2, k) = φ.1 (z.1, z.2, k) := by
  intro k
  have hinter : h.intermediate (z.1, z.2, k) = φ.1 (z.1, z.2, k) := by
    by_contra hne
    rw [h.intermediateIsPatch] at hne
    obtain ⟨a, ha, hchange⟩ := patch_changed_spin_member h.outerDefects
      h.outerSeparated (z.1, z.2, k) hne
    exact hno (Sum.inl ⟨a, ha⟩) ⟨k, hchange⟩
  by_contra hne
  have hpatchne : h.finalSurface (z.1, z.2, k) ≠ h.intermediate (z.1, z.2, k) := by
    intro heq
    exact hne (heq.trans hinter)
  rw [h.finalIsPatch] at hpatchne
  obtain ⟨g, hg, hchange⟩ := patch_changed_spin_member h.innerDefects
    h.innerSeparated (z.1, z.2, k) hpatchne
  exact hno (Sum.inr ⟨g, hg⟩) ⟨k, hchange⟩

/-- Deleting every overlap component that carries no change on a physical column leaves both
lower stages unchanged on that column. -/
theorem interfaceComponents_selectedFinal_eq_on_column
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (z : Square)
    (hkeep : ∀ d : HistoryDefect h, historyDefectChangesColumn h z d →
      keep ((historyOverlapGraph h).connectedComponentMk d))
    (k : ℤ) :
    h.finalSurface (z.1, z.2, k) =
      sosSelectedFinal h keep (z.1, z.2, k) := by
  classical
  let c : Cube := (z.1, z.2, k)
  have houterKeep : ∀ d ∈ h.outerDefects,
      d.configuration c ≠ φ.1 c → d ∈ sosSelectedOuterSubfamily h keep := by
    intro d hd hchange
    let a : HistoryOuterDefect h := ⟨d, hd⟩
    have hka := hkeep (Sum.inl a) (by
      simp [historyDefectChangesColumn, a]
      exact ⟨k, hchange⟩)
    exact Finset.mem_filter.mpr ⟨hd, ⟨hd, hka⟩⟩
  have hinter : h.intermediate c = sosSelectedIntermediate h keep c := by
    rw [h.intermediateIsPatch]
    exact (combineAxisDefectSubfamily_eq_of_changesRetained
      h.outerDefects (sosSelectedOuterSubfamily h keep)
      h.outerSeparated (sosSelectedOuterSubfamily_separated h keep)
      (Finset.filter_subset _ _) c houterKeep).symm
  by_cases hs : ∃ g : HistoryInnerDefect h,
      g.val.configuration c ≠ h.intermediate c
  · obtain ⟨g, hchange⟩ := hs
    have hkg := hkeep (Sum.inr g) (by
      simp [historyDefectChangesColumn]
      exact ⟨k, hchange⟩)
    have hgkeep : g.val ∈ sosSelectedInnerSubfamily h keep :=
      Finset.mem_filter.mpr ⟨g.property, ⟨g.property, hkg⟩⟩
    have hgSupport : axisPlanePoint 1 c ∈ axisSupportLift 1 g.val.support :=
      g.val.supportLiftEq ▸ axisDefectSupport_of_spin_ne 1 g.val.configuration
        h.intermediate c hchange
    have hsource : h.finalSurface c = g.val.configuration c := by
      rw [h.finalIsPatch]
      exact combineAxisDefectFamily_eq_on_support h.innerDefects
        h.innerSeparated g.val g.property c hgSupport
    have htarget : sosSelectedFinal h keep c = g.val.configuration c := by
      unfold sosSelectedFinal
      exact rebaseAxisDefectPatch_eq_on_support
        (sosSelectedInnerSubfamily h keep)
        (sosSelectedInnerSubfamily_separated h keep)
        (sosSelectedIntermediate h keep) g.val hgkeep c hgSupport
    exact hsource.trans htarget.symm
  · have hnoRawChange : ∀ d ∈ h.innerDefects,
        d.configuration c = h.intermediate c := by
      intro d hd
      by_contra hchange
      exact hs ⟨⟨d, hd⟩, hchange⟩
    have hsource : h.finalSurface c = h.intermediate c := by
      rw [h.finalIsPatch]
      by_cases hsup : ∃ d ∈ h.innerDefects,
          axisPlanePoint 1 c ∈ axisSupportLift 1 d.support
      · obtain ⟨d, hd, hds⟩ := hsup
        rw [combineAxisDefectFamily_eq_on_support h.innerDefects
          h.innerSeparated d hd c hds]
        exact hnoRawChange d hd
      · exact combineAxisDefectFamily_eq_off_support h.innerDefects
          h.innerSeparated c (by
            intro d hd hds
            exact hsup ⟨d, hd, hds⟩)
    have htarget : sosSelectedFinal h keep c =
        sosSelectedIntermediate h keep c := by
      unfold sosSelectedFinal
      change rebaseAxisDefectPatch (sosSelectedInnerSubfamily h keep)
        (sosSelectedInnerSubfamily_separated h keep)
        (sosSelectedIntermediate h keep) c = sosSelectedIntermediate h keep c
      by_cases hsup : ∃ d ∈ sosSelectedInnerSubfamily h keep,
          axisPlanePoint 1 c ∈ axisSupportLift 1 d.support
      · obtain ⟨d, hd, hds⟩ := hsup
        rw [rebaseAxisDefectPatch_eq_on_support
          (sosSelectedInnerSubfamily h keep)
          (sosSelectedInnerSubfamily_separated h keep)
          (sosSelectedIntermediate h keep) d hd c hds]
        have hdold := (Finset.mem_filter.mp hd).1
        exact (hnoRawChange d hdold).trans hinter
      · unfold rebaseAxisDefectPatch
        split
        · rename_i he
          exact False.elim (hsup he)
        · rfl
    calc
      h.finalSurface c = h.intermediate c := hsource
      _ = sosSelectedIntermediate h keep c := hinter
      _ = sosSelectedFinal h keep c := htarget.symm

/-- A shared oriented reference face fixes the complete vertical reference column. This is the
column form of the reference-pattern agreement. -/
theorem interfaceComponents_referenceColumn_eq
    (hφ : IsMonotoneSurface φ.1)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (z : Square) (hq : columnReferenceFace φ.1 z ∈ P) :
    ∀ k : ℤ, φ.1 (z.1, z.2, k) = ψ.1 (z.1, z.2, k) := by
  obtain ⟨M, hM⟩ := φ.property
  obtain ⟨N, hN⟩ := ψ.property
  have hφgraph := graphConfiguration_of_verticalAntitone φ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM 2) hφ.2.2
  have hψgraph := graphConfiguration_of_verticalAntitone ψ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N ψ.1 hN 2) hψ.2.2
  have hheight := (columnReferenceFace_mem_iff φ.1 ψ.1 hψgraph z).mp
    (hψP hq)
  intro k
  rw [hφgraph z k, hψgraph z k, hheight]

/-- The outer patch in a transported lower component agrees with its source on every column
whose reference face is in the transported footprint. -/
theorem interfaceComponentsLowerTransport_intermediate_column
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (z : Square) (hq : columnReferenceFace φ.1 z ∈ P) (k : ℤ) :
    sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
        X P hfoot hψP (z.1, z.2, k) = X.history.intermediate (z.1, z.2, k) := by
  classical
  let c : Cube := (z.1, z.2, k)
  let Fnew := sosPositiveLocality_outerDefectFamily (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  have hFnew := sosPositiveLocality_outerDefectFamily_separated
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have href := interfaceComponents_referenceColumn_eq hφ hψ P hψP z hq
  change combineAxisDefectFamily n Θ₁ Θ₂ 0 ψ.1 Fnew hFnew c =
    X.history.intermediate c
  rw [X.history.intermediateIsPatch]
  by_cases hs : ∃ a : HistoryOuterDefect X.history,
      axisPlanePoint 0 c ∈ axisSupportLift 0 a.val.support
  · obtain ⟨a, ha⟩ := hs
    let b := sosPositiveLocality_outerDefectTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP a
    have hb : b ∈ Fnew := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hbSupport : axisPlanePoint 0 c ∈ axisSupportLift 0 b.support := by
      simpa [b, sosPositiveLocality_outerDefectTransport_support] using ha
    have hnew := combineAxisDefectFamily_eq_on_support Fnew hFnew b hb c hbSupport
    have hold := combineAxisDefectFamily_eq_on_support X.history.outerDefects
      X.history.outerSeparated a.val a.property c ha
    have hcfg : b.configuration c = a.val.configuration c := by
      change rebaseAxisDefectPatch ({a.val} :
          Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1))
          (sosPositiveLocality_singletonSeparated a.val) ψ.1 c = a.val.configuration c
      have hqSupport :
          (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈
            a.val.support := by
        simpa [axisSupportLift] using ha
      exact sosPositiveLocality_rebase_value_on_support a.val c hqSupport
    calc
      combineAxisDefectFamily n Θ₁ Θ₂ 0 ψ.1 Fnew hFnew c = b.configuration c := hnew
      _ = a.val.configuration c := hcfg
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          X.history.outerDefects X.history.outerSeparated c := hold.symm
  · have hnewOff : ∀ d ∈ Fnew,
        axisPlanePoint 0 c ∉ axisSupportLift 0 d.support := by
      intro d hd hdc
      rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
      apply hs
      refine ⟨a, ?_⟩
      simpa [sosPositiveLocality_outerDefectTransport_support] using hdc
    rw [combineAxisDefectFamily_eq_off_support Fnew hFnew c hnewOff,
      combineAxisDefectFamily_eq_off_support X.history.outerDefects
        X.history.outerSeparated c (fun a ha hq => hs ⟨⟨a, ha⟩, hq⟩)]
    exact (href k).symm

/-- The complete lower SOS history transported across references agrees with its source on a
column carrying a face of its component footprint. Both stages use the same transported defect
supports and preserve the states on those supports. -/
theorem interfaceComponentsLowerTransport_final_column
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (z : Square) (hq : columnReferenceFace φ.1 z ∈ P) (k : ℤ) :
    sosPositiveLocality_finalSurface (hφ := hφ) (hψ := hψ)
        X P hfoot hψP (z.1, z.2, k) = X.history.finalSurface (z.1, z.2, k) := by
  classical
  let c : Cube := (z.1, z.2, k)
  let Fnew := sosPositiveLocality_innerDefectFamily (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  have hFnew := sosPositiveLocality_innerDefectFamily_separated
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hinter := interfaceComponentsLowerTransport_intermediate_column
    X hψ P hfoot hψP z hq k
  change combineAxisDefectFamily n Θ₁ Θ₂ 1
      (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) Fnew hFnew c = X.history.finalSurface c
  rw [X.history.finalIsPatch]
  by_cases hs : ∃ g : HistoryInnerDefect X.history,
      axisPlanePoint 1 c ∈ axisSupportLift 1 g.val.support
  · obtain ⟨g, hg⟩ := hs
    let b := sosPositiveLocality_innerDefectTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g
      (X.allDefectsInComponent (Sum.inr g))
    have hb : b ∈ Fnew := Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
    have hbSupport : axisPlanePoint 1 c ∈ axisSupportLift 1 b.support := by
      simpa [b, sosPositiveLocality_innerDefectTransport_support] using hg
    have hnew := combineAxisDefectFamily_eq_on_support Fnew hFnew b hb c hbSupport
    have hold := combineAxisDefectFamily_eq_on_support X.history.innerDefects
      X.history.innerSeparated g.val g.property c hg
    have hcfg : b.configuration c = g.val.configuration c := by
      change rebaseAxisDefectPatch ({g.val} :
          Finset (AxisTorusDefect n Θ₁ Θ₂ 1 X.history.intermediate))
          (sosPositiveLocality_singletonSeparated g.val)
          (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
            X P hfoot hψP) c = g.val.configuration c
      have hqSupport :
          (QuotientAddGroup.mk (axisPlanePoint 1 c) : AxisSquareTorus n Θ₁ Θ₂ 1) ∈
            g.val.support := by
        simpa [axisSupportLift] using hg
      exact sosPositiveLocality_rebase_value_on_support g.val c hqSupport
    calc
      combineAxisDefectFamily n Θ₁ Θ₂ 1
          (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
            X P hfoot hψP) Fnew hFnew c = b.configuration c := hnew
      _ = g.val.configuration c := hcfg
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 1 X.history.intermediate
          X.history.innerDefects X.history.innerSeparated c := hold.symm
  · have hnewOff : ∀ d ∈ Fnew,
        axisPlanePoint 1 c ∉ axisSupportLift 1 d.support := by
      intro d hd hdc
      rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
      apply hs
      refine ⟨g, ?_⟩
      simpa [sosPositiveLocality_innerDefectTransport_support] using hdc
    rw [combineAxisDefectFamily_eq_off_support Fnew hFnew c hnewOff,
      combineAxisDefectFamily_eq_off_support X.history.innerDefects
        X.history.innerSeparated c (fun g hg hq => hs ⟨⟨g, hg⟩, hq⟩), hinter]

/-- The isolated lower history at one lower-overlap component is a genuine single-component
carrier for the SOS locality transport. -/
noncomputable def interfaceLocalityLowerSOSCarrier
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent) :
    SosSingleComponentHistory n Θ₁ Θ₂ φ hφ := by
  let hC := (sosGrouping_componentHistory G.history.lower C).1
  have hc : (historyOverlapGraph hC).Connected :=
    (sosGrouping_componentHistory G.history.lower C).2.1
  letI : Subsingleton ((historyOverlapGraph hC).ConnectedComponent) :=
    hc.preconnected.subsingleton_connectedComponent
  let C' := (historyOverlapGraph hC).connectedComponentMk (Classical.choice hc.nonempty)
  refine ⟨hC, C', ?_⟩
  intro d
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff C' d).2
    (Subsingleton.elim _ _)

/-- Isolating a lower SOS component retains exactly its lifted assigned footprint. -/
theorem interfaceLocalityLowerSOSCarrier_footprint
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent) :
    sosSingleComponentFootprint (interfaceLocalityLowerSOSCarrier G C) =
      historyFootprint G.history.lower C := by
  classical
  let h := G.history.lower
  let keep : (historyOverlapGraph h).ConnectedComponent → Prop := fun D => D = C
  let hC := (sosGrouping_componentHistory h C).1
  let X := interfaceLocalityLowerSOSCarrier G C
  let e := sosGrouping_selectedDefectEquiv h keep
  change historyFootprint hC X.component = historyFootprint h C
  ext q
  constructor
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    let a : SosGroupingSelectedIndex h keep := e.symm d
    have he : e a = d := e.apply_symm_apply d
    have hCmem : a.1 ∈ C.supp := by
      apply (SimpleGraph.ConnectedComponent.mem_supp_iff C a.1).2
      exact a.2
    have hq' : q ∈ historyAssignedFootprint hC (e a) := by
      simpa [he] using hqd
    have hassigned := sosGrouping_selectedDefectEquiv_footprint h keep a
    exact Set.mem_iUnion₂.mpr ⟨a.1, hCmem,
      (congrArg (fun A : Set OrientedReferenceFace => q ∈ A) hassigned).mp hq'⟩
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    let a : SosGroupingSelectedIndex h keep :=
      ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff C d).mp hd⟩
    let d' := e a
    have hd' : d' ∈ X.component.supp := X.allDefectsInComponent d'
    have hassigned := sosGrouping_selectedDefectEquiv_footprint h keep a
    exact Set.mem_iUnion₂.mpr ⟨d', hd',
      (congrArg (fun A : Set OrientedReferenceFace => q ∈ A) hassigned).mpr hqd⟩

/-- Transport one isolated lower component to a second monotone reference containing the
component footprint. -/
noncomputable def interfaceComponentsLowerComponentTransport
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} {hψ : IsMonotoneSurface ψ.1}
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent) :
    SosIndependentHistoryComponent n Θ₁ Θ₂ ψ hψ := by
  let X := interfaceLocalityLowerSOSCarrier G C
  let PC := historyFootprint G.history.lower C
  have hPC : PC ⊆ P :=
    (interfaceProposedGroup_lowerFootprint_subset G C).trans hGP
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X PC
    (interfaceLocalityLowerSOSCarrier_footprint G C)
    (fun q hq => hψP (hPC hq))
  exact ⟨Y.history, Y.component⟩

/-- Lower-component transport preserves its assigned common-lift footprint. -/
theorem interfaceComponentsLowerComponentTransport_footprint
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} {hψ : IsMonotoneSurface ψ.1}
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent) :
    sosIndependentHistoryComponentFootprint (φ := ψ) (hφ := hψ)
        (interfaceComponentsLowerComponentTransport G P hGP hψP C) =
      historyFootprint G.history.lower C := by
  let X := interfaceLocalityLowerSOSCarrier G C
  let PC := historyFootprint G.history.lower C
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X PC
    (interfaceLocalityLowerSOSCarrier_footprint G C)
    (fun q hq => hψP (hGP (interfaceProposedGroup_lowerFootprint_subset G C hq)))
  change sosSingleComponentFootprint Y = PC
  exact sosPositiveLocality_componentHistoryTransport_footprint
    (hφ := hφ) (hψ := hψ) X PC
    (interfaceLocalityLowerSOSCarrier_footprint G C)
    (fun q hq => hψP (hGP (interfaceProposedGroup_lowerFootprint_subset G C hq)))

/-- All lower components of a proposed base component remain pairwise disjoint after local
transport, so the SOS insertion reconstructs a lower history over the second reference. -/
theorem interfaceComponentsLowerComponentTransport_pairwiseDisjoint
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} {hψ : IsMonotoneSurface ψ.1}
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    ∀ C ∈ interfaceProposedLowerComponentFinset G,
      ∀ D ∈ interfaceProposedLowerComponentFinset G, C ≠ D →
        Disjoint
          (sosIndependentHistoryComponentFootprint (φ := ψ) (hφ := hψ)
            (interfaceComponentsLowerComponentTransport G P hGP hψP C))
          (sosIndependentHistoryComponentFootprint (φ := ψ) (hφ := hψ)
            (interfaceComponentsLowerComponentTransport G P hGP hψP D)) := by
  intro C hC D hD hne
  rw [interfaceComponentsLowerComponentTransport_footprint G P hGP hψP C,
    interfaceComponentsLowerComponentTransport_footprint G P hGP hψP D]
  exact historyFootprint_disjoint G.history.lower C D hne

/-- The lower SOS history obtained by transporting every lower component in a base component and
inserting those histories over the second reference. -/
noncomputable def interfaceComponentsLowerHistoryTransport
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} {hψ : IsMonotoneSurface ψ.1}
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    twoStepHistory n Θ₁ Θ₂ ψ hψ :=
  sosIndependentInsertedHistory (interfaceProposedLowerComponentFinset G)
    (interfaceComponentsLowerComponentTransport G P hGP hψP)
    (interfaceComponentsLowerComponentTransport_pairwiseDisjoint G P hGP hψP)

/-- After inserting every transported lower component, the assembled lower history retains the
source state on any column whose reference face belongs to one specified lower component. -/
theorem interfaceComponentsLowerHistoryTransport_final_column
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent)
    (hC : C ∈ interfaceProposedLowerComponentFinset G)
    (z : Square) (hq : columnReferenceFace φ.1 z ∈ historyFootprint G.history.lower C)
    (k : ℤ) :
    (interfaceComponentsLowerHistoryTransport (ψ := ψ) (hψ := hψ)
      G P hGP hψP).finalSurface
        (z.1, z.2, k) = G.history.lower.finalSurface (z.1, z.2, k) := by
  classical
  let PC := historyFootprint G.history.lower C
  let Y := interfaceLocalityLowerSOSCarrier G C
  have hPC : PC ⊆ P :=
    interfaceProposedGroup_lowerFootprint_subset G C |>.trans hGP
  have hψPC : PC ⊆ orientedReferenceFaces ψ.1 := fun q hq => hψP (hPC hq)
  let q := columnReferenceFace φ.1 z
  have hqP : q ∈ P := hGP (interfaceProposedGroup_lowerFootprint_subset G C hq)
  obtain ⟨Mψ, hMψ⟩ := ψ.property
  have hψgraph := graphConfiguration_of_verticalAntitone ψ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ Mψ ψ.1 hMψ 2) hψ.2.2
  have hcolumnFace : columnReferenceFace ψ.1 z = q := by
    have hheight := (columnReferenceFace_mem_iff φ.1 ψ.1 hψgraph z).mp (hψP hqP)
    simp [q, columnReferenceFace, hheight]
  let I := interfaceProposedLowerComponentFinset G
  let YT := interfaceComponentsLowerComponentTransport
    (ψ := ψ) (hψ := hψ) G P hGP hψP C
  let X : (historyOverlapGraph G.history.lower).ConnectedComponent →
      SosIndependentHistoryComponent n Θ₁ Θ₂ ψ hψ :=
    interfaceComponentsLowerComponentTransport G P hGP hψP
  let hd := interfaceComponentsLowerComponentTransport_pairwiseDisjoint
    (ψ := ψ) (hψ := hψ) G P hGP hψP
  let H := sosIndependentInsertedHistory I X hd
  let i : {D // D ∈ I} := ⟨C, hC⟩
  let Cnew := sosGrouping_insertedComponent I X hd i
  let keepNew := fun D => D = Cnew
  have hqNew : q ∈ historyFootprint H Cnew := by
    rw [sosGrouping_insertedComponent_rawFootprint I X hd i,
      interfaceComponentsLowerComponentTransport_footprint G P hGP hψP C]
    simpa [q] using hq
  have hkeepNew : ∀ d : HistoryDefect H,
      historyDefectChangesColumn H z d →
        keepNew ((historyOverlapGraph H).connectedComponentMk d) := by
    intro d hchange
    change (historyOverlapGraph H).connectedComponentMk d = Cnew
    by_contra hne
    have hface := historyDefectChangesColumn_face_mem H z d hchange
    have hfaceD := historyAssignedFootprint_subset_component H d hface
    exact (Set.disjoint_left.mp (historyFootprint_disjoint H Cnew
      ((historyOverlapGraph H).connectedComponentMk d) (fun heq => hne heq.symm))
      hqNew (hcolumnFace ▸ hfaceD))
  have hglobal := interfaceComponents_selectedFinal_eq_on_column H keepNew z hkeepNew k
  have hrestriction := sosGrouping_insertedRestriction_eq I X hd i
  have hglobalComponent :
      sosSelectedFinal H keepNew (z.1, z.2, k) =
        (sosIndependentHistoryComponentHistory (X C)).finalSurface
          (z.1, z.2, k) := by
    have hselectedFinal := interfaceComponents_selectedHistoryFinal H keepNew
    have hrestrictionDef :
        sosGrouping_insertedRestriction I X hd i = sosSelectedTwoStepHistory H keepNew := rfl
    calc
      sosSelectedFinal H keepNew (z.1, z.2, k) =
          (sosSelectedTwoStepHistory H keepNew).finalSurface (z.1, z.2, k) :=
        congrArg (fun s : Cube → Bool => s (z.1, z.2, k)) hselectedFinal.symm
      _ = (sosGrouping_insertedRestriction I X hd i).finalSurface (z.1, z.2, k) :=
        congrArg (fun h : twoStepHistory n Θ₁ Θ₂ ψ hψ => h.finalSurface (z.1, z.2, k))
          hrestrictionDef.symm
      _ = (sosIndependentHistoryComponentHistory (X C)).finalSurface (z.1, z.2, k) :=
        congrArg (fun h : twoStepHistory n Θ₁ Θ₂ ψ hψ => h.finalSurface (z.1, z.2, k))
          hrestriction
  have htransport := interfaceComponentsLowerTransport_final_column
    Y hψ PC (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC z hq k
  have hsourceSelected :
      (interfaceLocalityLowerSOSCarrier G C).history.finalSurface
          (z.1, z.2, k) = G.history.lower.finalSurface (z.1, z.2, k) := by
    let keepOld : (historyOverlapGraph G.history.lower).ConnectedComponent → Prop :=
      fun D => D = C
    have hkeepOld : ∀ d : HistoryDefect G.history.lower,
        historyDefectChangesColumn G.history.lower z d →
          keepOld ((historyOverlapGraph G.history.lower).connectedComponentMk d) := by
      intro d hchange
      change (historyOverlapGraph G.history.lower).connectedComponentMk d = C
      by_contra hne
      have hface := historyDefectChangesColumn_face_mem G.history.lower z d hchange
      have hfaceD := historyAssignedFootprint_subset_component G.history.lower d hface
      exact (Set.disjoint_left.mp (historyFootprint_disjoint G.history.lower C
        ((historyOverlapGraph G.history.lower).connectedComponentMk d)
        (fun heq => hne heq.symm))
        hq hfaceD)
    have hselected := interfaceComponents_selectedFinal_eq_on_column
      G.history.lower keepOld z hkeepOld k
    have hselectedFinal := interfaceComponents_selectedHistoryFinal
      G.history.lower keepOld
    have hcarrier :
        (interfaceLocalityLowerSOSCarrier G C).history =
          sosSelectedTwoStepHistory G.history.lower keepOld := rfl
    calc
      (interfaceLocalityLowerSOSCarrier G C).history.finalSurface (z.1, z.2, k) =
          sosSelectedFinal G.history.lower keepOld (z.1, z.2, k) :=
        by
          rw [hcarrier]
          exact congrArg (fun s : Cube → Bool => s (z.1, z.2, k)) hselectedFinal
      _ = G.history.lower.finalSurface (z.1, z.2, k) := hselected.symm
  have htransport' :
      (sosIndependentHistoryComponentHistory (X C)).finalSurface
          (z.1, z.2, k) =
        (interfaceLocalityLowerSOSCarrier G C).history.finalSurface
          (z.1, z.2, k) := by
    have hsourceConnected : (historyOverlapGraph Y.history).Connected := by
      simpa [Y, interfaceLocalityLowerSOSCarrier, sosGrouping_componentHistory] using
        sosGrouping_singleComponent_connected G.history.lower C
    have htargetConnected : (historyOverlapGraph YT.history).Connected := by
      change (historyOverlapGraph
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          Y PC (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC)).Connected
      exact (sosPositiveLocality_historyOverlapGraphIso
        (hφ := hφ) (hψ := hψ) Y PC
        (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC).connected_iff.mp
        hsourceConnected
    have htargetIsolated :
        sosIndependentHistoryComponentHistory YT = YT.history := by
      change sosSelectedTwoStepHistory YT.history
        (fun D => D = YT.component) = YT.history
      exact sosGrouping_connectedIsolation_eq YT.history htargetConnected YT.component
    calc
      (sosIndependentHistoryComponentHistory (X C)).finalSurface (z.1, z.2, k) =
          YT.history.finalSurface (z.1, z.2, k) := by
        calc
          (sosIndependentHistoryComponentHistory (X C)).finalSurface (z.1, z.2, k) =
              (sosIndependentHistoryComponentHistory YT).finalSurface (z.1, z.2, k) := rfl
          _ = YT.history.finalSurface (z.1, z.2, k) :=
            congrArg (fun h : twoStepHistory n Θ₁ Θ₂ ψ hψ =>
              h.finalSurface (z.1, z.2, k)) htargetIsolated
      _ = (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) Y PC
          (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC).history.finalSurface
            (z.1, z.2, k) := rfl
      _ = Y.history.finalSurface (z.1, z.2, k) := by
        change (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          Y PC (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC).finalSurface
            (z.1, z.2, k) = _
        rw [interfaceComponents_localityTransportHistoryFinal hψ Y PC
          (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC]
        exact htransport
  simpa [H, interfaceComponentsLowerHistoryTransport, I, X, hd, keepNew] using
    hglobal.trans (hglobalComponent.trans (htransport'.trans hsourceSelected))

/-- A transported lower history agrees with its source on every column in a vertical base
defect's two-square neighborhood. If the column is carried by a lower component, use that
component's locality transport; otherwise both histories equal their respective references. -/
theorem interfaceComponentsLowerHistoryTransport_localAgreement
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (d : ↥G.history.verticalDefects) (z : Square)
    (hz : z ∈ nbhd2 (axisSupportLift 2 d.val.support)) (k : ℤ) :
    G.history.lower.finalSurface (z.1, z.2, k) =
      (interfaceComponentsLowerHistoryTransport (ψ := ψ) (hψ := hψ)
        G P hGP hψP).finalSurface
        (z.1, z.2, k) := by
  classical
  let q := columnReferenceFace φ.1 z
  have hqP : q ∈ P := hGP (interfaceProposedGroup_verticalFootprint_subset G d
    (interfaceBaseAssignedFootprint_columnFace
      G.history.lower G.history.verticalDefects d z hz))
  obtain ⟨Mψ, hMψ⟩ := ψ.property
  have hψgraph := graphConfiguration_of_verticalAntitone ψ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ Mψ ψ.1 hMψ 2) hψ.2.2
  have hcolumnFace : columnReferenceFace ψ.1 z = q := by
    have hheight := (columnReferenceFace_mem_iff φ.1 ψ.1 hψgraph z).mp (hψP hqP)
    simp [q, columnReferenceFace, hheight]
  let I := interfaceProposedLowerComponentFinset G
  by_cases hqLower : ∃ C, q ∈ historyFootprint G.history.lower C
  · obtain ⟨C, hqC⟩ := hqLower
    have hC : C ∈ I := by
      obtain ⟨e, heC, hqe⟩ := Set.mem_iUnion₂.mp hqC
      letI : Fintype (HistoryDefect G.history.lower) := Fintype.ofFinite _
      unfold I interfaceProposedLowerComponentFinset
      apply Finset.mem_image.mpr
      refine ⟨e, Finset.mem_univ _, ?_⟩
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff C e).mp heC
    exact (interfaceComponentsLowerHistoryTransport_final_column
      G hψ P hGP hψP C hC z hqC k).symm
  · have hqNoLower : ∀ C : (historyOverlapGraph G.history.lower).ConnectedComponent,
        q ∉ historyFootprint G.history.lower C := by
      intro C hqC
      exact hqLower ⟨C, hqC⟩
    let X : (historyOverlapGraph G.history.lower).ConnectedComponent →
        SosIndependentHistoryComponent n Θ₁ Θ₂ ψ hψ :=
      interfaceComponentsLowerComponentTransport G P hGP hψP
    let hd := interfaceComponentsLowerComponentTransport_pairwiseDisjoint
      (ψ := ψ) (hψ := hψ) G P hGP hψP
    let H := sosIndependentInsertedHistory I X hd
    have hnoSource : ∀ e : HistoryDefect G.history.lower,
        ¬ historyDefectChangesColumn G.history.lower z e := by
      intro e he
      have hface := historyDefectChangesColumn_face_mem G.history.lower z e he
      have hfaceC := historyAssignedFootprint_subset_component G.history.lower e hface
      exact hqNoLower ((historyOverlapGraph G.history.lower).connectedComponentMk e) hfaceC
    have hnoTarget : ∀ e : HistoryDefect H, ¬ historyDefectChangesColumn H z e := by
      intro e he
      have hface := historyDefectChangesColumn_face_mem H z e he
      have hfaceQ : q ∈ historyAssignedFootprint H e := hcolumnFace ▸ hface
      have hfaceC := historyAssignedFootprint_subset_component H e hfaceQ
      let Cnew := (historyOverlapGraph H).connectedComponentMk e
      obtain ⟨i, hi⟩ := (sosGrouping_insertedComponent_bijective I X hd).2 Cnew
      have hfaceC' : q ∈ historyFootprint H Cnew := by
        simpa [Cnew] using hfaceC
      have hfaceInput : q ∈ sosIndependentHistoryComponentFootprint (X i.1) := by
        rw [hi.symm, sosGrouping_insertedComponent_rawFootprint I X hd i] at hfaceC'
        exact hfaceC'
      rw [interfaceComponentsLowerComponentTransport_footprint G P hGP hψP i.1] at hfaceInput
      exact hqNoLower i.1 hfaceInput
    have hsourceRef := interfaceComponents_historyFinal_eq_reference_of_noColumnChange
      G.history.lower z hnoSource k
    have htargetRef := interfaceComponents_historyFinal_eq_reference_of_noColumnChange
      H z hnoTarget k
    have hreference := interfaceComponents_referenceColumn_eq hφ hψ P hψP z hqP k
    calc
      G.history.lower.finalSurface (z.1, z.2, k) = φ.1 (z.1, z.2, k) := hsourceRef
      _ = ψ.1 (z.1, z.2, k) := hreference
      _ = H.finalSurface (z.1, z.2, k) := htargetRef.symm

end
end TiltedIsing.Impl.Interface

end
