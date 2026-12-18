-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsInsertion
public import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncodingLower

import TiltedIsing.Impl.Sos.PositiveGroupingNodeUniqueness

/-! # Cross-reference transport for one complete base interface component

The lower SOS components are transported with `sosPositiveLocality`; the third-stage states are
rebased over the transported lower history using the column-local agreement proved in the lower
encoding layer (the proof of Lemma 3.24 [`lem:interface-components`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The lower history obtained by rebasing and reinserting every lower SOS component. -/
noncomputable def interfaceComponentsTransportLowerHistory
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) : twoStepHistory n Θ₁ Θ₂ ψ hψ :=
  interfaceComponentsLowerHistoryTransport (ψ := ψ) (hψ := hψ) G P hGP hψP

/-- The lower reference agrees with its source throughout the anchored neighborhood of a
third-stage defect. -/
theorem interfaceComponentsTransportVerticalLocalAgreement
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (d : ↥G.history.verticalDefects) (c : Cube)
    (hc : axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.val.support)) :
    G.history.lower.finalSurface c =
      (interfaceComponentsTransportLowerHistory G hψ P hGP hψP).finalSurface c := by
  let z : Square := axisPlanePoint 2 c
  have hz : z ∈ nbhd2 (axisSupportLift 2 d.val.support) := by
    simpa [z] using hc
  simpa [z, axisPlanePoint, interfaceComponentsTransportLowerHistory] using
    interfaceComponentsLowerHistoryTransport_localAgreement
      G hψ P hGP hψP d z hz c.2.2

/-- The third-stage state rebased over the transported lower history. -/
noncomputable def interfaceComponentsTransportVerticalDefect
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (d : ↥G.history.verticalDefects) :
    AxisTorusDefect n Θ₁ Θ₂ 2
      (interfaceComponentsTransportLowerHistory G hψ P hGP hψP).finalSurface :=
  interfaceProposedRebasedVerticalDefect_of_localAgreement
    (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
    d.val (interfaceComponentsTransportVerticalLocalAgreement G hψ P hGP hψP d)

/-- The transported vertical family, indexed by the original third-stage states. -/
noncomputable def interfaceComponentsTransportVerticalFamily
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 2
      (interfaceComponentsTransportLowerHistory G hψ P hGP hψP).finalSurface) :=
  Finset.univ.image (interfaceComponentsTransportVerticalDefect G hψ P hGP hψP)

/-- Rebase all third-stage states of one proposed base component over a locally encoded lower
history, retaining their quotient supports and exact local reference data. -/
noncomputable def interfaceComponentsTransportCompleteHistory
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    : CompleteInterfaceHistory n Θ₁ Θ₂ ψ hψ := by
  classical
  let L := interfaceComponentsTransportLowerHistory G hψ P hGP hψP
  let hLocal := interfaceComponentsTransportVerticalLocalAgreement G hψ P hGP hψP
  let rebase := interfaceComponentsTransportVerticalDefect G hψ P hGP hψP
  let F := interfaceComponentsTransportVerticalFamily G hψ P hGP hψP
  have hNonempty : ∀ d ∈ F, d.support.Nonempty := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
    simpa [rebase, interfaceComponentsTransportVerticalDefect,
      interfaceProposedRebasedVerticalDefect_of_localAgreement_support] using
      G.history.verticalNonempty a.val a.property
  have hSeparated : AxisDefectFamilySeparated F := by
    intro d hd e he hne q hq r hr htouch
    rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp he with ⟨b, -, rfl⟩
    have hsuppA : (rebase a).support = a.val.support := by
      change (interfaceProposedRebasedVerticalDefect_of_localAgreement L a.val
        (hLocal a)).support = a.val.support
      exact interfaceProposedRebasedVerticalDefect_of_localAgreement_support L a.val
        (hLocal a)
    have hsuppB : (rebase b).support = b.val.support := by
      change (interfaceProposedRebasedVerticalDefect_of_localAgreement L b.val
        (hLocal b)).support = b.val.support
      exact interfaceProposedRebasedVerticalDefect_of_localAgreement_support L b.val
        (hLocal b)
    have hqOld : q ∈ a.val.support := by
      rw [← hsuppA]
      exact hq
    have hrOld : r ∈ b.val.support := by
      rw [← hsuppB]
      exact hr
    by_cases hab : a = b
    · subst b
      exact hne rfl
    · have hab' : a.val ≠ b.val := by
        intro heq
        exact hab (Subtype.ext heq)
      exact G.history.verticalSeparated a.val a.property b.val b.property hab'
        q hqOld r hrOld htouch
  let output := combineAxisDefectFamily n Θ₁ Θ₂ 2 L.finalSurface F hSeparated
  let ref : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨L.finalSurface, L.finalPeriodic⟩
  let M := L.finalPeriodic.choose
  have hcarrier : L.finalSurface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    L.finalPeriodic.choose_spec
  have hfix : tetris 2 L.finalSurface = L.finalSurface :=
    axisConfigTetris_eq_self_of_antitone 2 M L.finalSurface hcarrier L.finalSos
  let h := axisConfigQuotientPeriodicHeight 2 M L.finalSurface hcarrier
  have href : axisRotatedConfig 2 L.finalSurface = sosSpin h.1 := by
    simpa [h, axisConfigQuotientPeriodicHeight] using
      axisRotatedConfig_eq_sosSpin_axisConfigHeight 2 M L.finalSurface hcarrier L.finalSos
  let e : Fin F.card ≃ {d // d ∈ F} :=
    (finCongr (Fintype.card_coe F).symm).trans (Fintype.equivFin {d // d ∈ F}).symm
  have hheight : ∀ d ∈ F, axisQuotientHeight d = h.1 := by
    intro d hd
    rw [axisQuotientHeight_eq_axisConfigHeight_of_sameTetrisImage d M hcarrier hfix]
    rfl
  have hpre := axisDefectFamily_quotientPreimagesOnReference F hNonempty hSeparated e h hheight href
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 2
  let D : Fin F.card → Set (TransverseQuotientSites Q) := fun j =>
    axisDefectSupportQuotient (e j).1
  let states : Fin F.card → Cube → Bool := fun j =>
    axisRotatedConfig 2 (e j).1.configuration
  have hgas : AdmissibleOneStep (combineQuotientPatches Q h D states) :=
    (interfaceVerticalGas Q h).1 F.card D states hpre.2.2.1
      (fun j => hpre.2.2.2.1 j) |>.2.1
  have hrotated : AdmissibleOneStep (axisRotatedConfig 2 output) := by
    rw [hpre.2.2.2.2.2]
    exact hgas
  have hAdmissible : AdmissibleOneStep output := by
    have hrotate (σ : Cube → Bool) : axisRotatedConfig 2 σ = σ := by
      funext c
      rfl
    simpa only [hrotate] using hrotated
  have hnoBubble : PlaneNoBubble output :=
    (admissibleOneStep_iff_planeNoBubble _).mp hAdmissible |>.1
  have houtputPatch :
      rebaseAxisDefectPatch F hSeparated L.finalSurface = output := by
    funext c
    exact rebaseAxisDefectPatch_eq_of_reference_eq F hSeparated L.finalSurface c rfl
  have hperiodic : ∃ M' : ℕ, output ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M' := by
    rw [← houtputPatch]
    exact rebaseAxisDefectPatch_periodic F hSeparated ref
  have hTetris : tetris 2 output = L.finalSurface := by
    have h := combineAxisDefectFamily_tetrisImage 2 ref F hSeparated hfix (by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
      exact (rebase a).tetrisImage)
    simpa [output, ref] using h
  exact
    { lower := L
      verticalDefects := F
      verticalNonempty := hNonempty
      verticalSeparated := hSeparated
      interface := output
      interfaceAdmissible := hperiodic.imp fun M' hcfg =>
        ⟨hcfg, interfacePlaneNoBubble_to_isBubbleFree hcfg hnoBubble⟩
      interfaceIsPatch := rfl
      verticalTetris := hTetris }

/-- Every lower connected component is represented in the finite index used by the inserted
history. -/
theorem interfaceComponentsTransportLowerComponent_mem
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent) :
    C ∈ interfaceProposedLowerComponentFinset G := by
  classical
  letI : Fintype (HistoryDefect G.history.lower) := Fintype.ofFinite _
  rcases C.exists_rep with ⟨d, rfl⟩
  unfold interfaceProposedLowerComponentFinset
  exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩

/-- The lower connected components are carried bijectively by the inserted local SOS history. -/
noncomputable def interfaceComponentsTransportLowerComponentEquiv
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    (historyOverlapGraph G.history.lower).ConnectedComponent ≃
      (historyOverlapGraph
        (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)).ConnectedComponent := by
  classical
  let I := interfaceProposedLowerComponentFinset G
  let X := interfaceComponentsLowerComponentTransport (ψ := ψ) (hψ := hψ)
    G P hGP hψP
  let hd := interfaceComponentsLowerComponentTransport_pairwiseDisjoint
    (ψ := ψ) (hψ := hψ) G P hGP hψP
  let e := sosGrouping_insertedComponentEquiv I X hd
  let f (C : (historyOverlapGraph G.history.lower).ConnectedComponent) :=
    e ⟨C, interfaceComponentsTransportLowerComponent_mem G C⟩
  have hf : Function.Bijective f := by
    constructor
    · intro C D hCD
      have hsub : (⟨C, interfaceComponentsTransportLowerComponent_mem G C⟩ : ↥I) =
          ⟨D, interfaceComponentsTransportLowerComponent_mem G D⟩ := e.injective hCD
      exact congrArg Subtype.val hsub
    · intro D
      obtain ⟨i, hi⟩ := e.surjective D
      refine ⟨i.1, ?_⟩
      dsimp [f]
      congr 1
  exact Equiv.ofBijective f hf

/-- Local lower-component transport preserves its common-lift footprint inside the assembled
history. -/
theorem interfaceComponentsTransportLowerComponentEquiv_footprint
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent) :
    historyFootprint (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
        (interfaceComponentsTransportLowerComponentEquiv G hψ P hGP hψP C) =
      historyFootprint G.history.lower C := by
  classical
  let I := interfaceProposedLowerComponentFinset G
  let X := interfaceComponentsLowerComponentTransport (ψ := ψ) (hψ := hψ)
    G P hGP hψP
  let hd := interfaceComponentsLowerComponentTransport_pairwiseDisjoint
    (ψ := ψ) (hψ := hψ) G P hGP hψP
  change historyFootprint (sosIndependentInsertedHistory I X hd)
      (sosGrouping_insertedComponent I X hd
        ⟨C, interfaceComponentsTransportLowerComponent_mem G C⟩) = _
  rw [sosGrouping_insertedComponent_rawFootprint I X hd
      ⟨C, interfaceComponentsTransportLowerComponent_mem G C⟩]
  exact interfaceComponentsLowerComponentTransport_footprint G P hGP hψP C

/-- The third-stage defect rebase is a bijection of the actual finite defect carriers. -/
@[simp] theorem interfaceComponentsTransportVerticalDefect_support
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (d : ↥G.history.verticalDefects) :
    (interfaceComponentsTransportVerticalDefect G hψ P hGP hψP d).support =
      d.val.support := by
  exact interfaceProposedRebasedVerticalDefect_of_localAgreement_support
    (interfaceComponentsTransportLowerHistory G hψ P hGP hψP) d.val
    (interfaceComponentsTransportVerticalLocalAgreement G hψ P hGP hψP d)

/-- The third-stage defect rebase is a bijection of the actual finite defect carriers. -/
noncomputable def interfaceComponentsTransportVerticalEquiv
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    ↥G.history.verticalDefects ≃
      ↥(interfaceComponentsTransportVerticalFamily G hψ P hGP hψP) := by
  classical
  let f := interfaceComponentsTransportVerticalDefect G hψ P hGP hψP
  let F := interfaceComponentsTransportVerticalFamily G hψ P hGP hψP
  have hf : Function.Bijective (fun d : ↥G.history.verticalDefects =>
      (⟨f d, Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩⟩ : ↥F)) := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have hval := congrArg Subtype.val hab
      have hsupp := congrArg AxisTorusDefect.support hval
      change (interfaceComponentsTransportVerticalDefect G hψ P hGP hψP a).support =
        (interfaceComponentsTransportVerticalDefect G hψ P hGP hψP b).support at hsupp
      simp only [interfaceComponentsTransportVerticalDefect_support] at hsupp
      by_contra hne
      have hdisj := G.history.verticalSeparated a.val a.property b.val b.property hne
      obtain ⟨q, hq⟩ := G.history.verticalNonempty a.val a.property
      exact hdisj q hq q (hsupp ▸ hq) (Or.inl rfl)
    · intro d
      rcases Finset.mem_image.mp d.property with ⟨a, -, ha⟩
      refine ⟨a, ?_⟩
      apply Subtype.ext
      exact ha
  exact Equiv.ofBijective _ hf

@[simp] theorem interfaceComponentsTransportVerticalEquiv_apply_val
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (d : ↥G.history.verticalDefects) :
    (interfaceComponentsTransportVerticalEquiv G hψ P hGP hψP d).val =
      interfaceComponentsTransportVerticalDefect G hψ P hGP hψP d := rfl

/-- The complete base-object carrier is transported bijectively: lower connected components use
the SOS component equivalence and vertical defects use the local rebase. -/
noncomputable def interfaceComponentsTransportBaseObjectEquiv
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    InterfaceBaseObject G.history.lower G.history.verticalDefects ≃
      InterfaceBaseObject
        (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
        (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP) :=
  Equiv.sumCongr
    (interfaceComponentsTransportLowerComponentEquiv G hψ P hGP hψP)
    (interfaceComponentsTransportVerticalEquiv G hψ P hGP hψP)

/-- The local encoding preserves every base object's assigned reference footprint. -/
theorem interfaceComponentsTransportBaseObjectEquiv_footprint
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (a : InterfaceBaseObject G.history.lower G.history.verticalDefects) :
    interfaceBaseAssignedFootprint
        (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
        (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP)
        (interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP a) =
      interfaceBaseAssignedFootprint G.history.lower G.history.verticalDefects a := by
  cases a with
  | inl C =>
      exact interfaceComponentsTransportLowerComponentEquiv_footprint
        G hψ P hGP hψP C
  | inr d =>
      let N := nbhd2 (axisSupportLift 2 d.val.support)
      simp only [interfaceComponentsTransportBaseObjectEquiv, Equiv.sumCongr_apply,
        interfaceBaseAssignedFootprint]
      simp only [Sum.elim_inr, Sum.map_inr]
      have hcol : ∀ z : Square, z ∈ N → ∀ k : ℤ,
          φ.1 (z.1, z.2, k) = ψ.1 (z.1, z.2, k) := by
        intro z hz
        have hq := interfaceBaseAssignedFootprint_columnFace
          G.history.lower G.history.verticalDefects d z hz
        have hqP : columnReferenceFace φ.1 z ∈ P :=
          hGP (interfaceProposedGroup_verticalFootprint_subset G d hq)
        exact interfaceComponents_referenceColumn_eq hφ hψ P hψP z hqP
      change axisReferenceFootprint 2 ψ.1
          (nbhd2 (axisSupportLift 2
            (interfaceComponentsTransportVerticalEquiv G hψ P hGP hψP d).val.support))
        = axisReferenceFootprint 2 φ.1 N
      rw [interfaceComponentsTransportVerticalEquiv_apply_val,
        interfaceComponentsTransportVerticalDefect_support]
      ext q
      constructor
      · rintro ⟨hq, hq0, hq1⟩
        have hfirst : φ.1 q.1.1 = ψ.1 q.1.1 := by
          simpa [axisPlanePoint] using hcol (axisPlanePoint 2 q.1.1) hq0 q.1.1.2.2
        have hsecond :
            φ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) =
              ψ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) := by
          convert hcol (axisPlanePoint 2 (q.1.1 + TiltedIsing.unitVec q.1.2)) hq1
            (q.1.1 + TiltedIsing.unitVec q.1.2).2.2 using 1 <;> rfl
        exact ⟨(orientedReferenceFaces_mem_congr φ.1 ψ.1 q hfirst hsecond).mpr hq,
          hq0, hq1⟩
      · rintro ⟨hq, hq0, hq1⟩
        have hfirst : φ.1 q.1.1 = ψ.1 q.1.1 := by
          simpa [axisPlanePoint] using hcol (axisPlanePoint 2 q.1.1) hq0 q.1.1.2.2
        have hsecond :
            φ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) =
              ψ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) := by
          convert hcol (axisPlanePoint 2 (q.1.1 + TiltedIsing.unitVec q.1.2)) hq1
            (q.1.1 + TiltedIsing.unitVec q.1.2).2.2 using 1 <;> rfl
        exact ⟨(orientedReferenceFaces_mem_congr φ.1 ψ.1 q hfirst hsecond).mp hq,
          hq0, hq1⟩

/-- Rebasing a transported third-stage defect preserves its vertical excess. -/
theorem interfaceComponentsTransportVerticalDefect_energy
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (d : ↥G.history.verticalDefects) :
    (TiltedIsing.isingEnergy n
        (interfaceComponentsTransportVerticalDefect G hψ P hGP hψP d).configuration : ℝ) -
      TiltedIsing.isingEnergy n
        (interfaceComponentsTransportLowerHistory G hψ P hGP hψP).finalSurface =
    (TiltedIsing.isingEnergy n d.val.configuration : ℝ) -
      TiltedIsing.isingEnergy n G.history.lower.finalSurface := by
  let L := interfaceComponentsTransportLowerHistory G hψ P hGP hψP
  let τold : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨G.history.lower.finalSurface, G.history.lower.finalPeriodic⟩
  let τ := (⟨L.finalSurface, L.finalPeriodic⟩ : PeriodicTorusSurface n Θ₁ Θ₂)
  have henergy := sosPositiveLocality_rebase_energy (i := 2) (τ := τold) d.val τ (by
    intro b hb
    have hcols := axisBondColumns_mem_nbhd2 2
      (axisSupportLift 2 d.val.support) b hb
    exact ⟨(interfaceComponentsTransportVerticalLocalAgreement
        G hψ P hGP hψP d b.1 hcols.1).symm,
      (interfaceComponentsTransportVerticalLocalAgreement
        G hψ P hGP hψP d (b.1 + TiltedIsing.unitVec b.2) hcols.2).symm⟩)
  change (TiltedIsing.isingEnergy n
      (rebaseAxisDefectPatch ({d.val} : Finset
        (AxisTorusDefect n Θ₁ Θ₂ 2 G.history.lower.finalSurface))
        (sosPositiveLocality_singletonSeparated d.val) L.finalSurface) : ℤ) -
      TiltedIsing.isingEnergy n L.finalSurface = _ at henergy
  exact_mod_cast henergy

/-- Each transported lower component keeps its exact two-stage allocated excess. -/
theorem interfaceComponentsTransportLowerComponent_excess
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent) :
    historyComponentExcess (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
        (interfaceComponentsTransportLowerComponentEquiv G hψ P hGP hψP C) =
      historyComponentExcess G.history.lower C := by
  classical
  let PC := historyFootprint G.history.lower C
  let X := interfaceLocalityLowerSOSCarrier G C
  let hfoot := interfaceLocalityLowerSOSCarrier_footprint G C
  have hPC : PC ⊆ P :=
    (interfaceProposedGroup_lowerFootprint_subset G C).trans hGP
  have hψPC : PC ⊆ orientedReferenceFaces ψ.1 := fun q hq => hψP (hPC hq)
  let XT := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X PC hfoot hψPC
  let I := interfaceProposedLowerComponentFinset G
  let Xs := interfaceComponentsLowerComponentTransport (ψ := ψ) (hψ := hψ)
    G P hGP hψP
  let hd := interfaceComponentsLowerComponentTransport_pairwiseDisjoint
    (ψ := ψ) (hψ := hψ) G P hGP hψP
  let i : {D // D ∈ I} := ⟨C, interfaceComponentsTransportLowerComponent_mem G C⟩
  let D := interfaceComponentsTransportLowerComponentEquiv G hψ P hGP hψP C
  have hD : D = sosGrouping_insertedComponent I Xs hd i := by
    rfl
  have hXTconnected : (historyOverlapGraph XT.history).Connected := by
    change (historyOverlapGraph (sosPositiveLocality_historyTransport
      (hφ := hφ) (hψ := hψ) X PC hfoot hψPC)).Connected
    exact (sosPositiveLocality_historyOverlapGraphIso
      (hφ := hφ) (hψ := hψ) X PC hfoot hψPC).connected_iff.mp
      (sosGrouping_singleComponent_connected G.history.lower C)
  have htargetHistory : (sosGrouping_componentHistory
      (interfaceComponentsTransportLowerHistory G hψ P hGP hψP) D).1 = XT.history := by
    rw [hD]
    change sosGrouping_insertedRestriction I Xs hd i = XT.history
    rw [sosGrouping_insertedRestriction_eq]
    change sosIndependentHistoryComponentHistory
        (⟨XT.history, XT.component⟩ : SosIndependentHistoryComponent n Θ₁ Θ₂ ψ hψ) =
      XT.history
    exact sosGrouping_connectedIsolation_eq XT.history hXTconnected XT.component
  have htargetTotal :
      sosComponentTotalExcess (interfaceComponentsTransportLowerHistory G hψ P hGP hψP) D =
        XT.history.excess := by
    calc
      _ = (sosGrouping_componentHistory
          (interfaceComponentsTransportLowerHistory G hψ P hGP hψP) D).1.excess :=
        (sosGrouping_componentHistory_excess
          (interfaceComponentsTransportLowerHistory G hψ P hGP hψP) D).symm
      _ = XT.history.excess := congrArg twoStepHistory.excess htargetHistory
  have hsourceTotal :
      sosComponentTotalExcess G.history.lower C = X.history.excess := by
    simpa [X, interfaceLocalityLowerSOSCarrier] using
      (sosGrouping_componentHistory_excess G.history.lower C).symm
  have htransport := sosPositiveLocality_componentHistoryTransport_excess
    (hφ := hφ) (hψ := hψ) X PC hfoot hψPC
  calc
    historyComponentExcess
        (interfaceComponentsTransportLowerHistory G hψ P hGP hψP) D =
        sosComponentTotalExcess
          (interfaceComponentsTransportLowerHistory G hψ P hGP hψP) D :=
      (sosComponentTotalExcess_eq_historyComponentExcess
        (interfaceComponentsTransportLowerHistory G hψ P hGP hψP) D).symm
    _ = XT.history.excess := htargetTotal
    _ = X.history.excess := htransport
    _ = sosComponentTotalExcess G.history.lower C := hsourceTotal.symm
    _ = historyComponentExcess G.history.lower C :=
      sosComponentTotalExcess_eq_historyComponentExcess G.history.lower C

/-- The local base-object equivalence preserves each allocated excess. -/
theorem interfaceComponentsTransportBaseObjectEquiv_excess
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (a : InterfaceBaseObject G.history.lower G.history.verticalDefects) :
    interfaceBaseObjectExcess
        (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
        (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP)
        (interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP a) =
      interfaceBaseObjectExcess G.history.lower G.history.verticalDefects a := by
  cases a with
  | inl C =>
      simpa [interfaceBaseObjectExcess, interfaceComponentsTransportBaseObjectEquiv] using
        interfaceComponentsTransportLowerComponent_excess G hψ P hGP hψP C
  | inr d =>
      simpa [interfaceBaseObjectExcess, interfaceComponentsTransportBaseObjectEquiv] using
        interfaceComponentsTransportVerticalDefect_energy G hψ P hGP hψP d

/-- The base overlap graph is preserved by local transport. -/
noncomputable def interfaceComponentsTransportBaseGraphIso
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    interfaceBaseOverlapGraph G.history.lower G.history.verticalDefects ≃g
      interfaceBaseOverlapGraph
        (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
        (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP) where
  toFun := interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP
  invFun := (interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP).symm
  left_inv := (interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP).left_inv
  right_inv := (interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP).right_inv
  map_rel_iff' := by
    intro a b
    simp only [interfaceBaseOverlapGraph]
    constructor
    · rintro ⟨hne, ⟨q, hqa, hqb⟩⟩
      refine ⟨?_, q, ?_, ?_⟩
      · intro hab
        exact hne (congrArg (interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP) hab)
      · exact (interfaceComponentsTransportBaseObjectEquiv_footprint G hψ P hGP hψP a) ▸ hqa
      · exact (interfaceComponentsTransportBaseObjectEquiv_footprint G hψ P hGP hψP b) ▸ hqb
    · rintro ⟨hne, ⟨q, hqa, hqb⟩⟩
      refine ⟨?_, q, ?_, ?_⟩
      · intro hab
        apply hne
        exact (interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP).injective hab
      · exact (interfaceComponentsTransportBaseObjectEquiv_footprint G hψ P hGP hψP a).symm ▸ hqa
      · exact (interfaceComponentsTransportBaseObjectEquiv_footprint G hψ P hGP hψP b).symm ▸ hqb

/-- Transport a one-component complete interface history to the second reference. -/
noncomputable def interfaceComponentsTransportGroup
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    @InterfaceProposedGroupHistory n Θ₁ Θ₂ ψ hψ := by
  let H := interfaceComponentsTransportCompleteHistory G hψ P hGP hψP
  let e := interfaceComponentsTransportBaseGraphIso G hψ P hGP hψP
  let C := e.connectedComponentEquiv G.component
  refine ⟨H, C, ?_⟩
  change ∀ b, b ∈ C.supp
  intro b
  let a := (interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP).symm b
  have ha : a ∈ G.component.supp := G.everyMemberBelongs a
  have haEq :
      (interfaceBaseOverlapGraph G.history.lower G.history.verticalDefects).connectedComponentMk a =
        G.component := (SimpleGraph.ConnectedComponent.mem_supp_iff G.component a).mp ha
  have heq : e a = b := (interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP).apply_symm_apply b
  have hbEq :
      (interfaceBaseOverlapGraph
        (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
        (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP)).connectedComponentMk (e a) = C := by
    change _ = G.component.map (↑(↑e :
      interfaceBaseOverlapGraph G.history.lower G.history.verticalDefects ↪g
        interfaceBaseOverlapGraph
          (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
          (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP)) :
          interfaceBaseOverlapGraph G.history.lower G.history.verticalDefects →g
            interfaceBaseOverlapGraph
              (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
              (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP))
    exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr haEq
  rw [← heq]
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff C (e a)).mpr hbEq

/-- Local transport preserves the assigned footprint of the selected base component. -/
theorem interfaceComponentsTransportGroup_footprint
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    interfaceProposedGroupFootprint
      (interfaceComponentsTransportGroup G hψ P hGP hψP) =
        interfaceProposedGroupFootprint G := by
  classical
  let e := interfaceComponentsTransportBaseGraphIso G hψ P hGP hψP
  let eObj := interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP
  change (⋃ b ∈ (e.connectedComponentEquiv G.component).supp,
        interfaceBaseAssignedFootprint
          (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
          (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP) b) =
      (⋃ a ∈ G.component.supp,
        interfaceBaseAssignedFootprint G.history.lower G.history.verticalDefects a)
  ext q
  constructor
  · intro hq
    obtain ⟨b, hb, hqb⟩ := Set.mem_iUnion₂.mp hq
    have hbEq :
        (interfaceBaseOverlapGraph
          (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
          (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP)).connectedComponentMk b =
          e.connectedComponentEquiv G.component :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hb
    let a := eObj.symm b
    have haEq :
        (interfaceBaseOverlapGraph G.history.lower G.history.verticalDefects).connectedComponentMk a =
          G.component := by
      change (interfaceBaseOverlapGraph G.history.lower G.history.verticalDefects).connectedComponentMk
        (e.symm b) = G.component
      exact SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hbEq
    have ha : a ∈ G.component.supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff G.component a).mpr haEq
    have hab : eObj a = b := by
      exact eObj.apply_symm_apply b
    have hqa : q ∈ interfaceBaseAssignedFootprint G.history.lower
        G.history.verticalDefects a := by
      rw [← hab] at hqb
      exact (interfaceComponentsTransportBaseObjectEquiv_footprint
        G hψ P hGP hψP a) ▸ hqb
    exact Set.mem_iUnion₂.mpr ⟨a, ha, hqa⟩
  · intro hq
    obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.mp hq
    let b := eObj a
    have haEq :
        (interfaceBaseOverlapGraph G.history.lower G.history.verticalDefects).connectedComponentMk a =
          G.component :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff G.component a).mp ha
    have hbEq :
        (interfaceBaseOverlapGraph
          (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
          (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP)).connectedComponentMk b =
          e.connectedComponentEquiv G.component := by
      change (interfaceBaseOverlapGraph
        (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
        (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP)).connectedComponentMk
          (e a) = e.connectedComponentEquiv G.component
      exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr haEq
    have hb : b ∈ (e.connectedComponentEquiv G.component).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hbEq
    have hqb : q ∈ interfaceBaseAssignedFootprint
        (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
        (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP) b :=
      (interfaceComponentsTransportBaseObjectEquiv_footprint
        G hψ P hGP hψP a).symm ▸ hqa
    exact Set.mem_iUnion₂.mpr ⟨b, hb, hqb⟩

/-- The lower SOS component selected after transport is exactly the reverse local transport of
the corresponding inserted component. This is the componentwise inverse used to establish the
full three-stage encoding. -/
theorem interfaceComponentsTransportLowerComponent_roundtrip
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent) :
    (interfaceComponentsLowerComponentTransport
      (ψ := φ) (hψ := hφ)
      (interfaceComponentsTransportGroup G hψ P hGP hψP) P
      (by rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]; exact hGP)
      hφP (interfaceComponentsTransportLowerComponentEquiv G hψ P hGP hψP C)).history =
      (sosGrouping_componentHistory G.history.lower C).1 := by
  classical
  let Hψ := interfaceComponentsTransportLowerHistory G hψ P hGP hψP
  let Gψ := interfaceComponentsTransportGroup G hψ P hGP hψP
  let e := interfaceComponentsTransportLowerComponentEquiv G hψ P hGP hψP
  let PC := historyFootprint G.history.lower C
  have hψPC : PC ⊆ orientedReferenceFaces ψ.1 := fun q hq =>
    hψP (hGP (interfaceProposedGroup_lowerFootprint_subset G C hq))
  have hφPC : PC ⊆ orientedReferenceFaces φ.1 := fun q hq =>
    hφP (hGP (interfaceProposedGroup_lowerFootprint_subset G C hq))
  let X := interfaceLocalityLowerSOSCarrier G C
  let XT := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X PC
    (interfaceLocalityLowerSOSCarrier_footprint G C)
    hψPC
  let Y := interfaceLocalityLowerSOSCarrier Gψ (e C)
  let I := interfaceProposedLowerComponentFinset G
  let Xs := interfaceComponentsLowerComponentTransport
    (ψ := ψ) (hψ := hψ) G P hGP hψP
  let hd := interfaceComponentsLowerComponentTransport_pairwiseDisjoint
    (ψ := ψ) (hψ := hψ) G P hGP hψP
  let i : {D // D ∈ I} :=
    ⟨C, interfaceComponentsTransportLowerComponent_mem G C⟩
  have hXTConnected : (historyOverlapGraph XT.history).Connected := by
    change (historyOverlapGraph
      (sosPositiveLocality_historyTransport
        (hφ := hφ) (hψ := hψ) X PC
        (interfaceLocalityLowerSOSCarrier_footprint G C)
        hψPC)).Connected
    exact (sosPositiveLocality_historyOverlapGraphIso (hφ := hφ) (hψ := hψ)
      X PC (interfaceLocalityLowerSOSCarrier_footprint G C)
      hψPC).connected_iff.mp
      (sosGrouping_singleComponent_connected G.history.lower C)
  have hTargetHistory : (sosGrouping_componentHistory Hψ (e C)).1 = XT.history := by
    change (sosGrouping_insertedRestriction I Xs hd i) = XT.history
    rw [sosGrouping_insertedRestriction_eq]
    change sosIndependentHistoryComponentHistory
        (⟨XT.history, XT.component⟩ : SosIndependentHistoryComponent n Θ₁ Θ₂ ψ hψ) = XT.history
    exact sosGrouping_connectedIsolation_eq XT.history hXTConnected XT.component
  have hYHistory : Y.history = XT.history := by
    change (sosGrouping_componentHistory Hψ (e C)).1 = XT.history
    exact hTargetHistory
  have hYFootprint : sosSingleComponentFootprint Y = PC := by
    calc
      _ = historyFootprint Hψ (e C) := interfaceLocalityLowerSOSCarrier_footprint Gψ (e C)
      _ = PC := interfaceComponentsTransportLowerComponentEquiv_footprint
        G hψ P hGP hψP C
  have hYXT : Y = XT :=
    sosPositiveLocality_singleComponentHistory_ext_of_history_eq hYHistory
  let eLocal := sosPositiveLocality_footprintHistoryEquiv
    (hφ := hφ) (hψ := hψ) PC hφPC hψPC
  have hXTFootprint : sosSingleComponentFootprint XT = PC :=
    sosPositiveLocality_componentHistoryTransport_footprint
      (hφ := hφ) (hψ := hψ) X PC
      (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC
  have hData :
      (⟨XT, hXTFootprint⟩ : {Z : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ //
        sosSingleComponentFootprint Z = PC}) = ⟨Y, hYFootprint⟩ := by
    apply Subtype.ext
    exact hYXT.symm
  have hReverse := congrArg eLocal.symm hData
  have hRound : eLocal.symm ⟨XT, hXTFootprint⟩ =
      (⟨X, interfaceLocalityLowerSOSCarrier_footprint G C⟩ :
        {Z : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ //
          sosSingleComponentFootprint Z = PC}) := by
    exact eLocal.symm_apply_apply ⟨X, interfaceLocalityLowerSOSCarrier_footprint G C⟩
  change (eLocal.symm ⟨Y, hYFootprint⟩).1.history =
    (sosGrouping_componentHistory G.history.lower C).1
  have hXConnected : (historyOverlapGraph X.history).Connected :=
    sosGrouping_singleComponent_connected G.history.lower C
  have hXIsolated : X.history = (sosGrouping_componentHistory G.history.lower C).1 := rfl
  calc
    (eLocal.symm ⟨Y, hYFootprint⟩).1.history =
        (eLocal.symm ⟨XT, hXTFootprint⟩).1.history :=
      congrArg (fun Z : {Z : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ //
        sosSingleComponentFootprint Z = PC} => Z.1.history) hReverse.symm
    _ = X.history := congrArg (fun Z : {Z : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ //
      sosSingleComponentFootprint Z = PC} => Z.1.history) hRound
    _ = (sosGrouping_componentHistory G.history.lower C).1 := hXIsolated

/-- Reinserting the reverse transports of all lower components recovers the original lower SOS
history. The proof matches every isolated component in both directions. -/
theorem interfaceComponentsTransportLowerHistory_roundtrip
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    interfaceComponentsLowerHistoryTransport
      (ψ := φ) (hψ := hφ)
      (interfaceComponentsTransportGroup G hψ P hGP hψP) P
      (by rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]; exact hGP)
      hφP = G.history.lower := by
  classical
  let Gψ := interfaceComponentsTransportGroup G hψ P hGP hψP
  let e := interfaceComponentsTransportLowerComponentEquiv G hψ P hGP hψP
  let Hψ := interfaceComponentsTransportLowerHistory G hψ P hGP hψP
  let hGψP : interfaceProposedGroupFootprint Gψ ⊆ P := by
    rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]
    exact hGP
  let Iback := interfaceProposedLowerComponentFinset Gψ
  let Xback := interfaceComponentsLowerComponentTransport
    (ψ := φ) (hψ := hφ) Gψ P hGψP hφP
  let hdback := interfaceComponentsLowerComponentTransport_pairwiseDisjoint
    (ψ := φ) (hψ := hφ) Gψ P hGψP hφP
  let Lback := interfaceComponentsLowerHistoryTransport
    (ψ := φ) (hψ := hφ) Gψ P hGψP hφP
  let eback := sosGrouping_insertedComponentEquiv Iback Xback hdback
  have hbackComponent (D : (historyOverlapGraph Hψ).ConnectedComponent)
      (hD : D ∈ Iback) :
      (sosGrouping_componentHistory Lback (eback ⟨D, hD⟩)).1 = (Xback D).history := by
    change sosGrouping_insertedRestriction Iback Xback hdback ⟨D, hD⟩ = _
    rw [sosGrouping_insertedRestriction_eq]
    have hconnected : (historyOverlapGraph (Xback D).history).Connected := by
      change (historyOverlapGraph (sosPositiveLocality_historyTransport
        (hφ := hψ) (hψ := hφ)
        (interfaceLocalityLowerSOSCarrier Gψ D)
        (historyFootprint Hψ D)
        (interfaceLocalityLowerSOSCarrier_footprint Gψ D)
        (fun q hq => hφP (hGψP (interfaceProposedGroup_lowerFootprint_subset Gψ D hq))))).Connected
      exact (sosPositiveLocality_historyOverlapGraphIso (hφ := hψ) (hψ := hφ)
        (interfaceLocalityLowerSOSCarrier Gψ D) (historyFootprint Hψ D)
        (interfaceLocalityLowerSOSCarrier_footprint Gψ D)
        (fun q hq => hφP (hGψP (interfaceProposedGroup_lowerFootprint_subset Gψ D hq)))).connected_iff.mp
        (sosGrouping_singleComponent_connected Hψ D)
    exact sosGrouping_connectedIsolation_eq (Xback D).history hconnected (Xback D).component
  apply Eq.symm
  apply sosGrouping_history_eq_of_componentMatches
  · intro C
    let D := e C
    have hD : D ∈ Iback := interfaceComponentsTransportLowerComponent_mem Gψ D
    let i : {D // D ∈ Iback} := ⟨D, hD⟩
    refine ⟨eback i, ?_⟩
    calc
      (sosGrouping_componentHistory G.history.lower C).1 = (Xback D).history :=
        (interfaceComponentsTransportLowerComponent_roundtrip
          G hψ P hGP hψP hφP C).symm
      _ = (sosGrouping_componentHistory Lback (eback i)).1 :=
        (hbackComponent D hD).symm
  · intro Dback
    obtain ⟨i, rfl⟩ := eback.surjective Dback
    let C := e.symm i.1
    have he : e C = i.1 := e.apply_symm_apply i.1
    refine ⟨C, ?_⟩
    calc
      (sosGrouping_componentHistory Lback (eback i)).1 = (Xback i.1).history :=
        hbackComponent i.1 i.2
      _ = (sosGrouping_componentHistory G.history.lower C).1 := by
        rw [← he]
        exact interfaceComponentsTransportLowerComponent_roundtrip
          G hψ P hGP hψP hφP C

/-- Every third-stage defect returns to its original state after the lower history is transported
there and back. The local two-square agreement supplies both rebase directions. -/
theorem interfaceAxisDefectCast_configuration
    {h k : twoStepHistory n Θ₁ Θ₂ φ hφ} (e : h = k)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface) :
    (e ▸ d).configuration = d.configuration := by
  cases e
  rfl

theorem interfaceAxisDefectCast_support
    {h k : twoStepHistory n Θ₁ Θ₂ φ hφ} (e : h = k)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface) :
    (e ▸ d).support = d.support := by
  cases e
  rfl

theorem interfaceComponentsTransportVerticalDefect_roundtrip
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (d : ↥G.history.verticalDefects)
    (hLower : interfaceComponentsLowerHistoryTransport
      (ψ := φ) (hψ := hφ)
      (interfaceComponentsTransportGroup G hψ P hGP hψP) P
      (by rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]; exact hGP)
      hφP = G.history.lower) :
    interfaceComponentsTransportVerticalDefect
      (interfaceComponentsTransportGroup G hψ P hGP hψP) hφ P
      (by rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]; exact hGP)
      hφP
      (interfaceComponentsTransportVerticalEquiv G hψ P hGP hψP d) = hLower.symm ▸ d.val := by
  classical
  let Gψ := interfaceComponentsTransportGroup G hψ P hGP hψP
  let hGψP : interfaceProposedGroupFootprint Gψ ⊆ P := by
    rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]
    exact hGP
  let Hψ := interfaceComponentsTransportLowerHistory G hψ P hGP hψP
  let Lback := interfaceComponentsLowerHistoryTransport
    (ψ := φ) (hψ := hφ) Gψ P hGψP hφP
  have hLower' : Lback = G.history.lower := hLower
  have hLowerGψ :
      interfaceComponentsTransportLowerHistory Gψ (hψ := hφ) P hGψP hφP =
        G.history.lower := by
    change interfaceComponentsLowerHistoryTransport
      (ψ := φ) (hψ := hφ) Gψ P hGψP hφP = G.history.lower
    simpa [Gψ, hGψP] using hLower
  have hSurface : Lback.finalSurface = G.history.lower.finalSurface :=
    congrArg twoStepHistory.finalSurface hLower'
  let τ₀ : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨G.history.lower.finalSurface, G.history.lower.finalPeriodic⟩
  let τ₁ : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨Hψ.finalSurface, Hψ.finalPeriodic⟩
  let eForward := interfaceComponentsTransportVerticalEquiv G hψ P hGP hψP
  let d₁ : ↥Gψ.history.verticalDefects := by
    change ↥(interfaceComponentsTransportVerticalFamily G hψ P hGP hψP)
    exact eForward d
  let dψ := d₁.val
  let dψForward := interfaceComponentsTransportVerticalDefect G hψ P hGP hψP d
  have hdψ : dψ = dψForward :=
    interfaceComponentsTransportVerticalEquiv_apply_val G hψ P hGP hψP d
  have hdψMem : dψForward ∈ interfaceComponentsTransportVerticalFamily G hψ P hGP hψP := by
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
  have hdψMem' : dψ ∈ interfaceComponentsTransportVerticalFamily G hψ P hGP hψP := by
    rw [hdψ]
    exact hdψMem
  have hd₁ : d₁ = ⟨dψ, hdψMem'⟩ := by
    apply Subtype.ext
    rfl
  have hfix₁ : tetris 2 τ₁.1 = τ₁.1 :=
    axisConfigTetris_eq_self_of_antitone 2 τ₁.property.choose τ₁.1
      τ₁.property.choose_spec Hψ.finalSos
  have hLocalForward : ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint 2 c) : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ d.val.support →
        τ₀.1 c = τ₁.1 c := by
    intro c hc
    have hsupport : axisPlanePoint 2 c ∈ axisSupportLift 2 d.val.support := by
      simpa [axisSupportLift] using hc
    have hwindow : axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.val.support) :=
      mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint 2 c) (x := axisPlanePoint 2 c)
        hsupport (by simp [sqStarDist_eq_supDist])
    exact interfaceComponentsLowerHistoryTransport_localAgreement
      G hψ P hGP hψP d (axisPlanePoint 2 c) hwindow c.2.2
  have hadm : ∃ M : ℕ,
      rebaseAxisDefectPatch ({d.val} : Finset
        (AxisTorusDefect n Θ₁ Θ₂ 2 G.history.lower.finalSurface))
        (sosPositiveLocality_singletonSeparated d.val) τ₁.1 ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
        TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
          (rebaseAxisDefectPatch ({d.val} : Finset
            (AxisTorusDefect n Θ₁ Θ₂ 2 G.history.lower.finalSurface))
            (sosPositiveLocality_singletonSeparated d.val) τ₁.1) := by
    change ∃ M, dψForward.configuration ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M dψForward.configuration
    exact dψForward.periodicBubbleFree
  have hRound := sosPositiveLocality_rebase_roundtrip
    (i := 2) (τ := τ₀) d.val τ₁ hfix₁ hLocalForward hadm
  let dRebased : AxisTorusDefect n Θ₁ Θ₂ 2 Gψ.history.lower.finalSurface := by
    change AxisTorusDefect n Θ₁ Θ₂ 2
      (interfaceComponentsTransportLowerHistory G hψ P hGP hψP).finalSurface
    exact sosPositiveLocality_rebaseDefect d.val τ₁ hfix₁ hLocalForward hadm
  have hdψDef : dψForward = dRebased := by
    rfl
  have hCastConfig := interfaceAxisDefectCast_configuration hLowerGψ.symm d.val
  have hCastSupport := interfaceAxisDefectCast_support hLowerGψ.symm d.val
  have hcfg0 :
      (interfaceComponentsTransportVerticalDefect Gψ (hψ := hφ) P hGψP hφP d₁).configuration =
        d.val.configuration := by
    rw [hd₁]
    simp only [interfaceComponentsTransportVerticalDefect,
      interfaceProposedRebasedVerticalDefect_of_localAgreement,
      sosPositiveLocality_rebaseDefect]
    change rebaseAxisDefectPatch ({dψ} : Finset
        (AxisTorusDefect n Θ₁ Θ₂ 2 Gψ.history.lower.finalSurface))
        (sosPositiveLocality_singletonSeparated dψ) Lback.finalSurface =
      d.val.configuration
    rw [hdψ, hdψDef, hSurface]
    exact hRound
  have hcfg :
      (interfaceComponentsTransportVerticalDefect Gψ (hψ := hφ) P hGψP hφP d₁).configuration =
        (hLowerGψ.symm ▸ d.val).configuration := hcfg0.trans hCastConfig.symm
  have hsupp0 :
      (interfaceComponentsTransportVerticalDefect Gψ (hψ := hφ) P hGψP hφP d₁).support =
        d.val.support := by
    calc
      _ = dψ.support := interfaceComponentsTransportVerticalDefect_support
        Gψ hφ P hGψP hφP d₁
      _ = d.val.support := interfaceComponentsTransportVerticalDefect_support
        G hψ P hGP hψP d
  have hsupp :
      (interfaceComponentsTransportVerticalDefect Gψ (hψ := hφ) P hGψP hφP d₁).support =
        (hLowerGψ.symm ▸ d.val).support := by
    simpa [hCastSupport] using hsupp0
  have hEq := sosGrouping_axisDefect_ext _ _ hcfg hsupp
  change interfaceComponentsTransportVerticalDefect Gψ hφ P hGψP hφP d₁ =
    hLowerGψ.symm ▸ d.val
  exact hEq

/-- The complete transported third-stage family returns to the source family after the lower
history is transported back. -/
theorem interfaceComponentsTransportVerticalFamily_roundtrip
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    let Gψ := interfaceComponentsTransportGroup G hψ P hGP hψP
    let hGψP : interfaceProposedGroupFootprint Gψ ⊆ P := by
      rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]
      exact hGP
    let hLower := interfaceComponentsTransportLowerHistory_roundtrip
      G hψ P hGP hψP hφP
    HEq
      (interfaceComponentsTransportVerticalFamily
        Gψ hφ P hGψP hφP)
      G.history.verticalDefects ∧
    Finset.image (sosPositiveLocality_axisDefectCast
      (congrArg twoStepHistory.finalSurface hLower))
      (interfaceComponentsTransportVerticalFamily Gψ hφ P hGψP hφP) =
        G.history.verticalDefects := by
  classical
  let Gψ := interfaceComponentsTransportGroup G hψ P hGP hψP
  let hGψP : interfaceProposedGroupFootprint Gψ ⊆ P := by
    rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]
    exact hGP
  have hLower :
      interfaceComponentsTransportLowerHistory Gψ (hψ := hφ) P hGψP hφP =
        G.history.lower := by
    change interfaceComponentsLowerHistoryTransport
      (ψ := φ) (hψ := hφ) Gψ P hGψP hφP = G.history.lower
    exact interfaceComponentsTransportLowerHistory_roundtrip
      G hψ P hGP hψP hφP
  let Fback := interfaceComponentsTransportVerticalFamily Gψ hφ P hGψP hφP
  let hSurf := congrArg twoStepHistory.finalSurface hLower
  let hType : AxisTorusDefect n Θ₁ Θ₂ 2
      (interfaceComponentsTransportLowerHistory Gψ hφ P hGψP hφP).finalSurface =
      AxisTorusDefect n Θ₁ Θ₂ 2 G.history.lower.finalSurface := by
    exact congrArg (fun τ => AxisTorusDefect n Θ₁ Θ₂ 2 τ) hSurf
  let eCast : AxisTorusDefect n Θ₁ Θ₂ 2
      (interfaceComponentsTransportLowerHistory Gψ hφ P hGψP hφP).finalSurface ≃
      AxisTorusDefect n Θ₁ Θ₂ 2 G.history.lower.finalSurface := Equiv.cast hType
  have hRound (d : ↥G.history.verticalDefects) :
      interfaceComponentsTransportVerticalDefect Gψ hφ P hGψP hφP
        (interfaceComponentsTransportVerticalEquiv G hψ P hGP hψP d) = hLower.symm ▸ d.val := by
    have hr := interfaceComponentsTransportVerticalDefect_roundtrip
      G hψ P hGP hψP hφP d hLower
    change interfaceComponentsTransportVerticalDefect
      (interfaceComponentsTransportGroup G hψ P hGP hψP) hφ P
      (by rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]; exact hGP)
      hφP (interfaceComponentsTransportVerticalEquiv G hψ P hGP hψP d) =
        hLower.symm ▸ d.val at hr
    simpa [Gψ, hGψP] using hr
  have hCastEq (d : ↥G.history.verticalDefects) :
      hLower.symm ▸ d.val = eCast.symm d := by
    have h₁ : (hLower.symm ▸ d.val) ≍ d.val := @eqRec_heq
      (twoStepHistory n Θ₁ Θ₂ φ hφ)
      (fun H => AxisTorusDefect n Θ₁ Θ₂ 2 H.finalSurface)
      G.history.lower
      (interfaceComponentsTransportLowerHistory Gψ hφ P hGψP hφP)
      hLower.symm d.val
    have h₂ : eCast.symm d ≍ d.val := by
      change cast hType.symm d.val ≍ d.val
      exact cast_heq hType.symm d.val
    exact eq_of_heq (h₁.trans h₂.symm)
  have hRoundCast (d : ↥G.history.verticalDefects) :
      interfaceComponentsTransportVerticalDefect Gψ hφ P hGψP hφP
        (interfaceComponentsTransportVerticalEquiv G hψ P hGP hψP d) = eCast.symm d :=
    (hRound d).trans (hCastEq d)
  have hMap : Fback.map eCast.toEmbedding = G.history.verticalDefects := by
    apply Finset.ext
    intro d
    constructor
    · intro hd
      rcases Finset.mem_map.mp hd with ⟨dBack, hdBack, hcast⟩
      rcases Finset.mem_image.mp hdBack with ⟨dψ, -, hback⟩
      rcases Finset.mem_image.mp dψ.property with ⟨d₀, -, hforward⟩
      have hψeq : dψ = interfaceComponentsTransportVerticalEquiv G hψ P hGP hψP d₀ := by
        apply Subtype.ext
        exact hforward.symm
      have hcastBack : eCast dBack = d₀ := by
        calc
          eCast dBack = eCast (interfaceComponentsTransportVerticalDefect Gψ hφ P hGψP hφP dψ) := by
            rw [hback]
          _ = d₀ := by
            rw [hψeq]
            rw [hRoundCast d₀]
            exact eCast.apply_symm_apply d₀
      have hd₀ : d₀.val = d := hcastBack.symm.trans hcast
      exact hd₀ ▸ d₀.property
    · intro hd
      let d₀ : ↥G.history.verticalDefects := ⟨d, hd⟩
      refine Finset.mem_map.mpr ⟨
        interfaceComponentsTransportVerticalDefect Gψ hφ P hGψP hφP
          (interfaceComponentsTransportVerticalEquiv G hψ P hGP hψP d₀),
        Finset.mem_image.mpr ⟨
          interfaceComponentsTransportVerticalEquiv G hψ P hGP hψP d₀,
          Finset.mem_univ _, rfl⟩, ?_⟩
      simpa [eCast, d₀] using congrArg eCast (hRoundCast d₀)
  have hImage : Finset.image (sosPositiveLocality_axisDefectCast hSurf) Fback =
      G.history.verticalDefects := by
    change Fback.image eCast = G.history.verticalDefects
    exact (Finset.map_eq_image eCast.toEmbedding Fback).symm.trans hMap
  refine ⟨(Finset.map_cast_heq hType Fback).symm.trans (heq_of_eq hMap), ?_⟩
  convert hImage using 1 <;> rfl

/-- Reconstructing a complete history after transporting its components there and back recovers
the original history. -/
theorem interfaceCompleteHistory_ext
    {X Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ}
    (hLower : X.lower = Y.lower)
    (hVertical : HEq X.verticalDefects Y.verticalDefects)
    (hInterface : X.interface = Y.interface) : X = Y := by
  cases X with
  | mk xLower xVertical xNonempty xSeparated xInterface xAdmissible xPatch xTetris =>
    cases Y with
    | mk yLower yVertical yNonempty ySeparated yInterface yAdmissible yPatch yTetris =>
      cases hLower
      cases hVertical
      cases hInterface
      congr <;> apply Subsingleton.elim

theorem interfaceComponentsTransportCompleteHistory_roundtrip
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    interfaceComponentsTransportCompleteHistory
      (interfaceComponentsTransportGroup G hψ P hGP hψP)
      hφ P
      (by rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]; exact hGP)
      hφP = G.history := by
  classical
  let Gψ := interfaceComponentsTransportGroup G hψ P hGP hψP
  let hGψP : interfaceProposedGroupFootprint Gψ ⊆ P := by
    rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]
    exact hGP
  have hLower :
      interfaceComponentsTransportLowerHistory Gψ (hψ := hφ) P hGψP hφP =
        G.history.lower := by
    change interfaceComponentsLowerHistoryTransport
      (ψ := φ) (hψ := hφ) Gψ P hGψP hφP = G.history.lower
    exact interfaceComponentsTransportLowerHistory_roundtrip
      G hψ P hGP hψP hφP
  have hVertical := interfaceComponentsTransportVerticalFamily_roundtrip
    G hψ P hGP hψP hφP
  rcases hVertical with ⟨hVHEq, hVImage⟩
  have hInterface :
      (interfaceComponentsTransportCompleteHistory Gψ hφ P hGψP hφP).interface =
        G.history.interface := by
    dsimp only [interfaceComponentsTransportCompleteHistory]
    rw [G.history.interfaceIsPatch]
    change combineAxisDefectFamily n Θ₁ Θ₂ 2
        (interfaceComponentsTransportLowerHistory Gψ hφ P hGψP hφP).finalSurface
        (interfaceComponentsTransportVerticalFamily Gψ hφ P hGψP hφP)
        (interfaceComponentsTransportCompleteHistory Gψ hφ P hGψP hφP).verticalSeparated =
      combineAxisDefectFamily n Θ₁ Θ₂ 2 G.history.lower.finalSurface
        G.history.verticalDefects G.history.verticalSeparated
    exact sosPositiveLocality_combineAxisDefectFamily_eq_of_cast_familyEq
      (congrArg twoStepHistory.finalSurface hLower)
      (interfaceComponentsTransportVerticalFamily Gψ hφ P hGψP hφP)
      G.history.verticalDefects
      (interfaceComponentsTransportCompleteHistory Gψ hφ P hGψP hφP).verticalSeparated
      G.history.verticalSeparated hVImage
  exact interfaceCompleteHistory_ext hLower hVHEq hInterface

theorem interfaceProposedGroupHistory_ext
    {G H : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ}
    (hHistory : G.history = H.history)
    (hComponent : HEq G.component H.component) : G = H := by
  cases G with
  | mk gHistory gComponent gAll =>
    cases H with
    | mk hHistory' hComponent' hAll' =>
      cases hHistory
      cases hComponent
      congr <;> apply Subsingleton.elim

abbrev InterfaceBaseObjectCarrierOfHistory
    (H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :=
  InterfaceBaseObject H.lower H.verticalDefects

abbrev InterfaceBaseComponentCarrierOfHistory
    (H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :=
  (interfaceBaseOverlapGraph H.lower H.verticalDefects).ConnectedComponent

theorem interfaceBaseComponent_cast_mem
    {X Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ} (e : X = Y)
    (C : InterfaceBaseComponentCarrierOfHistory X)
    (d : InterfaceBaseObjectCarrierOfHistory X) :
    d ∈ C.supp ↔
      cast (congrArg InterfaceBaseObjectCarrierOfHistory e) d ∈
        (cast (congrArg InterfaceBaseComponentCarrierOfHistory e) C).supp := by
  cases e
  rfl

/-- A one-component group assembled from any complete history is returned exactly by local
transport to the other reference and back. -/
theorem interfaceComponentsTransportGroup_roundtrip_of_data
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (hAll : ∀ d : InterfaceBaseObject X.lower X.verticalDefects, d ∈ C.supp)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    interfaceComponentsTransportGroup
      (interfaceComponentsTransportGroup ⟨X, C, hAll⟩ hψ P hGP hψP)
      hφ P
      (by
        rw [interfaceComponentsTransportGroup_footprint ⟨X, C, hAll⟩ hψ P hGP hψP]
        exact hGP)
      hφP = ⟨X, C, hAll⟩ := by
  classical
  let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := ⟨X, C, hAll⟩
  let Gψ := interfaceComponentsTransportGroup G hψ P hGP hψP
  let hGψP : interfaceProposedGroupFootprint Gψ ⊆ P := by
    rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]
    exact hGP
  let Gback := interfaceComponentsTransportGroup Gψ hφ P hGψP hφP
  have hHistory : Gback.history = X := by
    change interfaceComponentsTransportCompleteHistory Gψ hφ P hGψP hφP = X
    exact interfaceComponentsTransportCompleteHistory_roundtrip G hψ P hGP hψP hφP
  let hObj := congrArg InterfaceBaseObjectCarrierOfHistory hHistory
  let hComponentType := congrArg InterfaceBaseComponentCarrierOfHistory hHistory
  have hComponent : cast hComponentType Gback.component = C := by
    apply SimpleGraph.ConnectedComponent.supp_injective
    ext d
    constructor
    · intro _
      exact hAll d
    · intro _
      let dBack := Equiv.cast hObj.symm d
      have hBack : dBack ∈ Gback.component.supp := Gback.everyMemberBelongs dBack
      have hCast := (interfaceBaseComponent_cast_mem hHistory Gback.component dBack).mp hBack
      have hRound : Equiv.cast hObj dBack = d := (Equiv.cast hObj).apply_symm_apply d
      simpa [dBack, hRound] using hCast
  have hComponentHEq : HEq Gback.component C :=
    (cast_heq hComponentType Gback.component).symm.trans (heq_of_eq hComponent)
  exact interfaceProposedGroupHistory_ext hHistory hComponentHEq

theorem interfaceComponentsTransportGroup_roundtrip
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    interfaceComponentsTransportGroup
      (interfaceComponentsTransportGroup G hψ P hGP hψP)
      hφ P
      (by rw [interfaceComponentsTransportGroup_footprint G hψ P hGP hψP]; exact hGP)
      hφP = G := by
  cases G with
  | mk X C hAll =>
    exact interfaceComponentsTransportGroup_roundtrip_of_data
      X C hAll hψ P hGP hψP hφP

abbrev InterfaceLocalGroupCarrier
    (P : Set OrientedReferenceFace) :=
  {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ //
    interfaceProposedGroupFootprint G ⊆ P}

/-- The one-component local encoding as an equivalence of the actual group histories whose
assigned footprints lie in `P`. -/
noncomputable def interfaceComponentsLocalGroupEquiv
    (P : Set OrientedReferenceFace)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    InterfaceLocalGroupCarrier (φ := φ) (hφ := hφ) P ≃
      InterfaceLocalGroupCarrier (φ := ψ) (hφ := hψ) P where
  toFun G := ⟨interfaceComponentsTransportGroup G.1 hψ P G.2 hψP, by
    rw [interfaceComponentsTransportGroup_footprint G.1 hψ P G.2 hψP]
    exact G.2⟩
  invFun G := ⟨interfaceComponentsTransportGroup G.1 hφ P G.2 hφP, by
    rw [interfaceComponentsTransportGroup_footprint G.1 hφ P G.2 hφP]
    exact G.2⟩
  left_inv G := by
    apply Subtype.ext
    exact interfaceComponentsTransportGroup_roundtrip G.1 hψ P G.2 hψP hφP
  right_inv G := by
    apply Subtype.ext
    exact interfaceComponentsTransportGroup_roundtrip G.1 hφ P G.2 hφP hψP

/-- The selected three-stage component's full allocated energy is preserved by the local
encoding. -/
def interfaceProposedGroupEnergy
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) : ℝ :=
  (interfaceBaseFootprintComponents G.history.lower G.history.verticalDefects G.component).2

theorem interfaceComponentsTransportGroup_energy
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    (interfaceBaseFootprintComponents
        (interfaceComponentsTransportCompleteHistory G hψ P hGP hψP).lower
        (interfaceComponentsTransportCompleteHistory G hψ P hGP hψP).verticalDefects
        ((interfaceComponentsTransportBaseGraphIso G hψ P hGP hψP).connectedComponentEquiv
          G.component)).2 =
      (interfaceBaseFootprintComponents G.history.lower G.history.verticalDefects
        G.component).2 := by
  classical
  let eObj := interfaceComponentsTransportBaseObjectEquiv G hψ P hGP hψP
  let eGraph := interfaceComponentsTransportBaseGraphIso G hψ P hGP hψP
  let C := eGraph.connectedComponentEquiv G.component
  have hmem (a : InterfaceBaseObject G.history.lower G.history.verticalDefects) :
      a ∈ G.component.supp ↔ eObj a ∈ C.supp := by
    change ((interfaceBaseOverlapGraph G.history.lower G.history.verticalDefects).connectedComponentMk a =
        G.component) ↔
      ((interfaceBaseOverlapGraph
          (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
          (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP)).connectedComponentMk
        (eGraph a) = C)
    exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp).symm
  change (∑ b : InterfaceBaseObject
      (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
      (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP),
        if b ∈ C.supp then
          interfaceBaseObjectExcess
            (interfaceComponentsTransportLowerHistory G hψ P hGP hψP)
            (interfaceComponentsTransportVerticalFamily G hψ P hGP hψP) b else 0) =
    ∑ a : InterfaceBaseObject G.history.lower G.history.verticalDefects,
      if a ∈ G.component.supp then
        interfaceBaseObjectExcess G.history.lower G.history.verticalDefects a else 0
  symm
  apply Fintype.sum_equiv eObj
  intro a
  by_cases ha : a ∈ G.component.supp
  · have hb : eObj a ∈ C.supp := (hmem a).mp ha
    rw [if_pos ha, if_pos hb]
    exact (interfaceComponentsTransportBaseObjectEquiv_excess G hψ P hGP hψP a).symm
  · have hb : eObj a ∉ C.supp := fun hb => ha ((hmem a).mpr hb)
    rw [if_neg ha, if_neg hb]

end
end TiltedIsing.Impl.Interface

end
