-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ActualLayerEnergyCorrespondence

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

/-- The physical reference-face footprint induced by a support on the axis-one quotient
(Definition 3.14 [`def:history-footprint`]; Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
def sosInnerQuotientSupportPhysicalFootprint {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ)
    (D : Set (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1))) :
    Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    axisReferenceFootprint 1 O.intermediate
      (nbhd2 (axisSupportLift 1 (axisQuotientSetToAxisSupport 1 D)))

theorem axisQuotientSetToAxisSupport_one_defect {n Θ₁ Θ₂ : ℕ+}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 1 φ) :
    axisQuotientSetToAxisSupport 1 (axisDefectSupportQuotient d) = d.support := by
  ext q
  change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 1) q ∈
      axisDefectSupportQuotient d ↔ q ∈ d.support
  change _ ↔ _
  cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 1
  rfl

/-- For each inner defect, the quotient support footprint is exactly its source inner
footprint on the common oriented-face carrier (Definition 3.14 [`def:history-footprint`]). -/
theorem sosInnerQuotientSupportPhysicalFootprint_eq_defect
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (O : SosOuterHistoryLayer φ hφ)
    (I : SosInnerHistoryLayer O) (d : AxisTorusDefect n Θ₁ Θ₂ 1 O.intermediate)
    (hd : d ∈ I.innerDefects) :
    sosInnerQuotientSupportPhysicalFootprint O (axisDefectSupportQuotient d) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        Interface.historyInnerFootprint (sosTwoStepHistoryAssemble O I)
          ⟨d, hd⟩ := by
  have hsupport := axisQuotientSetToAxisSupport_one_defect d
  unfold sosInnerQuotientSupportPhysicalFootprint
  rw [hsupport]
  rfl

theorem sosInnerQuotientSupportPhysicalFootprint_eq_historyDefect
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (O : SosOuterHistoryLayer φ hφ)
    (I : SosInnerHistoryLayer O)
    (d : Interface.HistoryInnerDefect (sosTwoStepHistoryAssemble O I)) :
    sosInnerQuotientSupportPhysicalFootprint O
        (axisDefectSupportQuotient d.1) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        Interface.historyInnerFootprint (sosTwoStepHistoryAssemble O I) d := by
  rcases d with ⟨d, hd⟩
  exact sosInnerQuotientSupportPhysicalFootprint_eq_defect O I d hd

private theorem sosOuterLayerAllowed_physicalFootprint
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (O : SosOuterHistoryLayer φ hφ)
    (I : SosInnerHistoryLayer O)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ))))
    (houter : sosOuterHistoryLayerAllowed φ hφ O W) :
    ∀ a : Interface.HistoryOuterDefect (sosTwoStepHistoryAssemble O I),
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        Interface.historyOuterFootprint (sosTwoStepHistoryAssemble O I) a ⊆
          sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W := by
  intro a
  have hsrc : sosBudgetOuterFootprintWindowImage φ hφ a.1 ⊆ W := houter a
  have hsrc' :
      (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)).symm ''
          sosOuterPhysicalFootprintOrbits
            (Interface.historyOuterFootprint (sosTwoStepHistoryAssemble O I) a)
            (by intro q hq; exact hq.1) ⊆ W := by
    simpa [sosBudgetOuterFootprintWindowImage, sosBudgetOuterFootprint,
      Interface.historyOuterFootprint, sosTwoStepHistoryAssemble] using hsrc
  exact (sosOuterPhysicalFootprint_window_iff
    (sosOuterSurfaceReference φ hφ)
    (Interface.historyOuterFootprint (sosTwoStepHistoryAssemble O I) a)
    (by intro q hq; exact hq.1) W).mp hsrc'

/-- The inner carried-footprint restriction is exactly the replacement-window test on quotient
support footprints. The outer condition is used on the newly created carriers, as in the source
argument (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosInnerLayerAllowed_iff_quotientFamilyWindow
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (O : SosOuterHistoryLayer φ hφ)
    (I : SosInnerHistoryLayer O)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ))))
    (houter : sosOuterHistoryLayerAllowed φ hφ O W) :
    sosInnerHistoryLayerAllowed φ hφ W O I ↔
      ∀ c ∈ (sosInnerLayerQuotientFamilyEquiv O I
        ⟨sosInnerLayerGoodDefects O I, sosInnerLayerGoodDefects_separated O I⟩).1,
        sosInnerQuotientSupportPhysicalFootprint O
          (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
            (sosInnerLayerQuotientHeight O) c.state) ⊆
          Interface.interfaceReplacementPatch n Θ₁ Θ₂ O.intermediate φ.1
            (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W) := by
  classical
  let H := sosTwoStepHistoryAssemble O I
  let G := sosInnerLayerGoodDefects O I
  let e := sosAxisQuotientDefectEquiv (Or.inr rfl)
    (sosInnerLayerQuotientHeight O) (sosInnerLayerQuotientHeight_reference O)
    (sosInnerLayerQuotientHeight_defect O)
  let familyEquiv := sosInnerLayerQuotientFamilyEquiv O I
    ⟨G, sosInnerLayerGoodDefects_separated O I⟩
  let patch := Interface.interfaceReplacementPatch n Θ₁ Θ₂ O.intermediate φ.1
    (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)
  have houterPhysical := sosOuterLayerAllowed_physicalFootprint O I W houter
  have hcarrier :
      sosInnerHistoryLayerAllowed φ hφ W O I ↔
        ∀ d : Interface.HistoryInnerDefect H,
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
              Interface.historyInnerFootprint H d ⊆ patch := by
    unfold sosInnerHistoryLayerAllowed
    change (∀ d : Interface.HistoryInnerDefect H,
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          Interface.historyCarriedFootprint H d ⊆
            sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W) ↔ _
    constructor
    · intro h d
      exact (sosPositiveBudget_innerWindow_iff_carriedWindow H
        (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)
        houterPhysical d).mp (h d)
    · intro h d
      exact (sosPositiveBudget_innerWindow_iff_carriedWindow H
        (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)
        houterPhysical d).mpr (h d)
  have hsupportActual :
      (∀ d : Interface.HistoryInnerDefect H,
        sosInnerQuotientSupportPhysicalFootprint O
          (axisDefectSupportQuotient d.1) ⊆ patch) ↔
      (∀ d : Interface.HistoryInnerDefect H,
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          Interface.historyInnerFootprint H d ⊆ patch) := by
    constructor
    · intro h d
      have hset : sosInnerQuotientSupportPhysicalFootprint O
          (axisDefectSupportQuotient d.1) =
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
            Interface.historyInnerFootprint H d := by
        simpa [H] using sosInnerQuotientSupportPhysicalFootprint_eq_historyDefect O I d
      intro q hq
      have hq' : q ∈ sosInnerQuotientSupportPhysicalFootprint O
          (axisDefectSupportQuotient d.1) := by
        rw [← hset] at hq
        exact hq
      exact h d hq'
    · intro h d
      have hset : sosInnerQuotientSupportPhysicalFootprint O
          (axisDefectSupportQuotient d.1) =
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
            Interface.historyInnerFootprint H d := by
        simpa [H] using sosInnerQuotientSupportPhysicalFootprint_eq_historyDefect O I d
      intro q hq
      have hq' : q ∈ quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          Interface.historyInnerFootprint H d := by
        rw [hset] at hq
        exact hq
      exact h d hq'
  have hrawGood :
      (∀ d : Interface.HistoryInnerDefect H,
        sosInnerQuotientSupportPhysicalFootprint O
          (axisDefectSupportQuotient d.1) ⊆ patch) ↔
      (∀ a ∈ G,
        sosInnerQuotientSupportPhysicalFootprint O
          (axisDefectSupportQuotient a.1) ⊆ patch) := by
    constructor
    · intro h a ha
      rcases Finset.mem_image.mp ha with ⟨d, hd, hda⟩
      have hv : d.1 = a.1 := congrArg (fun x : SosActualAxisDefectMember
          n Θ₁ Θ₂ 1 O.intermediate => x.1) hda
      have h' := h ⟨d.1, d.2⟩
      change sosInnerQuotientSupportPhysicalFootprint O
        (axisDefectSupportQuotient a.1) ⊆ patch
      rw [← hv]
      exact h'
    · intro h d
      let a : SosActualAxisDefectMember n Θ₁ Θ₂ 1 O.intermediate :=
        ⟨d.1, I.innerSupportsNonempty d.1 d.2,
          sosInnerLayer_defectAntitone O I d.1 d.2⟩
      have ha : a ∈ G := by
        apply Finset.mem_image.mpr
        refine ⟨⟨d.1, d.2⟩, by simp, ?_⟩
        apply Subtype.ext
        rfl
      have h' := h a ha
      change sosInnerQuotientSupportPhysicalFootprint O
        (axisDefectSupportQuotient d.1) ⊆ patch
      exact h'
  have hgoodQuotient :
      (∀ a ∈ G,
        sosInnerQuotientSupportPhysicalFootprint O
          (axisDefectSupportQuotient a.1) ⊆ patch) ↔
      (∀ c ∈ familyEquiv.1,
        sosInnerQuotientSupportPhysicalFootprint O
          (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
            (sosInnerLayerQuotientHeight O) c.state) ⊆ patch) := by
    constructor
    · intro h c hc
      rcases Finset.mem_map.mp hc with ⟨a, ha, hca⟩
      subst c
      have h' := h a ha
      have hs' : quotientFiberDefectSupport
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
          (sosInnerLayerQuotientHeight O) (e a).state =
          axisDefectSupportQuotient a.1 := by
        simpa [e] using sosInnerLayerQuotientFamilyEquiv_member_support O I a
      simpa [familyEquiv] using (show sosInnerQuotientSupportPhysicalFootprint O
          (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
            (sosInnerLayerQuotientHeight O) (e a).state) ⊆ patch by
          rw [hs']
          exact h')
    · intro h a ha
      have hc : e a ∈ familyEquiv.1 := by
        exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
      have h' := h (e a) hc
      have hs' : quotientFiberDefectSupport
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
          (sosInnerLayerQuotientHeight O) (e a).state =
          axisDefectSupportQuotient a.1 := by
        simpa [e] using sosInnerLayerQuotientFamilyEquiv_member_support O I a
      rw [hs'] at h'
      exact h'
  calc
    sosInnerHistoryLayerAllowed φ hφ W O I ↔
        ∀ d : Interface.HistoryInnerDefect H,
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
            Interface.historyInnerFootprint H d ⊆ patch := hcarrier
    _ ↔ ∀ d : Interface.HistoryInnerDefect H,
          sosInnerQuotientSupportPhysicalFootprint O
            (axisDefectSupportQuotient d.1) ⊆ patch := hsupportActual.symm
    _ ↔ ∀ a ∈ G,
          sosInnerQuotientSupportPhysicalFootprint O
            (axisDefectSupportQuotient a.1) ⊆ patch := hrawGood
    _ ↔ ∀ c ∈ familyEquiv.1,
          sosInnerQuotientSupportPhysicalFootprint O
            (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
              (sosInnerLayerQuotientHeight O) c.state) ⊆ patch := hgoodQuotient
    _ = _ := by rfl

end TiltedIsing.Impl.Sos

end
