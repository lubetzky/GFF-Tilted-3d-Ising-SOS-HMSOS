-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMixedEnvelopesTranslationEquiv
public import TiltedIsing.Impl.Sos.SosDiagonalTranslationLocality
public import TiltedIsing.Impl.Sos.MixedEnvelopesWitnessReindex
public import TiltedIsing.Impl.Lozenge.TorusCardinality

import Mathlib.Tactic

/-! # Locality data for diagonal translation of periodic SOS histories -/

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
attribute [local instance] Classical.propDecidable

noncomputable section

local instance sosMixedTranslationLocalityPeriodicTileDecidableEq
    (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

local instance sosMixedTranslationLocalityPeriodicTileFintype
    (n Θ₁ Θ₂ : ℕ+) : Fintype (PeriodicTile n Θ₁ Θ₂) := by
  letI : Finite (DiagonalTorus n Θ₁ Θ₂) := diagonalTorusFinite n Θ₁ Θ₂
  letI : Finite (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := inferInstance
  exact Fintype.ofFinite _

/-- The common-lift footprint of a translated connected history component is exactly the
translated image of the original footprint (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedTranslateHistoryFootprint_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    sosMixedTranslateOrientedFace K '' Interface.historyFootprint h C =
      Interface.historyFootprint (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C) := by
  classical
  let τ := sosMixedTranslateOrientedFaceEquiv K
  let e := sosMixedTranslateHistoryDefectEquiv K h
  let iso := sosMixedTranslateHistoryOverlapGraphIso K h
  let C' := sosMixedTranslateHistoryComponentEquiv K h C
  have hcomponent (d : Interface.HistoryDefect h) :
      d ∈ C.supp ↔ e d ∈ C'.supp := by
    change (Interface.historyOverlapGraph h).connectedComponentMk d = C ↔
      (Interface.historyOverlapGraph (sosMixedTranslateHistory K h)).connectedComponentMk
        (iso.toEquiv d) = iso.connectedComponentEquiv C
    exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
      (φ := iso) (C := C) (v := d)).symm
  ext q
  constructor
  · rintro ⟨r, hr, hqr⟩
    obtain ⟨d, hd, hq⟩ := Set.mem_iUnion₂.mp hr
    apply Set.mem_iUnion₂.mpr
    refine ⟨e d, (hcomponent d).mp hd, ?_⟩
    have him : sosMixedTranslateOrientedFace K r ∈
        sosMixedTranslateOrientedFace K '' Interface.historyAssignedFootprint h d :=
      ⟨r, hq, rfl⟩
    rw [sosMixedTranslateHistoryAssignedFootprint_eq K h d] at him
    simpa [hqr] using him
  · intro hq
    obtain ⟨d', hd', hq'⟩ := Set.mem_iUnion₂.mp hq
    let d := e.symm d'
    have hdeq : e d = d' := e.apply_symm_apply d'
    have hd : d ∈ C.supp := by
      apply (hcomponent d).2
      rw [hdeq]
      exact hd'
    have him : sosMixedTranslateOrientedFace K ''
        Interface.historyAssignedFootprint h d =
          Interface.historyAssignedFootprint (sosMixedTranslateHistory K h) (e d) :=
      sosMixedTranslateHistoryAssignedFootprint_eq K h d
    have hqimage : q ∈ sosMixedTranslateOrientedFace K ''
        Interface.historyAssignedFootprint h d := by
      rw [him]
      rw [hdeq]
      exact hq'
    rcases hqimage with ⟨r, hr, hqr⟩
    exact ⟨r, Set.mem_iUnion₂.mpr ⟨d, hd, hr⟩, hqr⟩

/-! The remaining covariance lemmas use the same graph component map directly. -/

/-- A defect remains in the correspondingly translated overlap component. -/
theorem sosMixedTranslateHistoryDefect_mem_component_iff
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (d : Interface.HistoryDefect h) :
    d ∈ C.supp ↔
      sosMixedTranslateHistoryDefectEquiv K h d ∈
        (sosMixedTranslateHistoryComponentEquiv K h C).supp := by
  let iso := sosMixedTranslateHistoryOverlapGraphIso K h
  change (Interface.historyOverlapGraph h).connectedComponentMk d = C ↔
    (Interface.historyOverlapGraph (sosMixedTranslateHistory K h)).connectedComponentMk
      (iso.toEquiv d) = iso.connectedComponentEquiv C
  exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
    (φ := iso) (C := C) (v := d)).symm

/-- The one-defect energy drop is unchanged under diagonal translation. -/
theorem sosMixedTranslateHistoryMemberExcess_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : Interface.HistoryDefect h) :
    sosHistoryMemberExcess (sosMixedTranslateHistory K h)
      (sosMixedTranslateHistoryDefectEquiv K h d) = sosHistoryMemberExcess h d := by
  cases d with
  | inl a =>
      change (axisTorusDefectExcess (sosMixedTranslateAxisDefect K a.1) : ℝ) =
        (axisTorusDefectExcess a.1 : ℝ)
      rw [axisTorusDefectExcess_eq, axisTorusDefectExcess_eq]
      have hconfig := sosMixedLiftTranslate_isingEnergy
        (Classical.choose a.1.periodicBubbleFree) a.1.configuration
        (Classical.choose_spec a.1.periodicBubbleFree).1 K
      have href := sosMixedLiftTranslate_isingEnergy
        (Classical.choose φ.property) φ.1 (Classical.choose_spec φ.property) K
      change (TiltedIsing.isingEnergy n
          (sosMixedLiftTranslateConfiguration K a.1.configuration) : ℝ) -
          (TiltedIsing.isingEnergy n
            (sosMixedLiftTranslateConfiguration K φ.1) : ℝ) =
        (TiltedIsing.isingEnergy n a.1.configuration : ℝ) -
          (TiltedIsing.isingEnergy n φ.1 : ℝ)
      rw [hconfig, href]
  | inr g =>
      change (axisTorusDefectExcess (sosMixedTranslateAxisDefect K g.1) : ℝ) =
        (axisTorusDefectExcess g.1 : ℝ)
      rw [axisTorusDefectExcess_eq, axisTorusDefectExcess_eq]
      have hconfig := sosMixedLiftTranslate_isingEnergy
        (Classical.choose g.1.periodicBubbleFree) g.1.configuration
        (Classical.choose_spec g.1.periodicBubbleFree).1 K
      have href := sosMixedLiftTranslate_isingEnergy
        (Classical.choose h.intermediatePeriodic) h.intermediate
        (Classical.choose_spec h.intermediatePeriodic) K
      change (TiltedIsing.isingEnergy n
          (sosMixedLiftTranslateConfiguration K g.1.configuration) : ℝ) -
          (TiltedIsing.isingEnergy n
            (sosMixedLiftTranslateConfiguration K h.intermediate) : ℝ) =
        (TiltedIsing.isingEnergy n g.1.configuration : ℝ) -
          (TiltedIsing.isingEnergy n h.intermediate : ℝ)
      rw [hconfig, href]

/-- Component excess is preserved by reindexing its defects along the history equivalence. -/
theorem sosMixedTranslateComponentTotalExcess_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    sosComponentTotalExcess (sosMixedTranslateHistory K h)
      (sosMixedTranslateHistoryComponentEquiv K h C) =
        sosComponentTotalExcess h C := by
  classical
  let e := sosMixedTranslateHistoryDefectEquiv K h
  have hmem (d : Interface.HistoryDefect h) :
      e d ∈ (sosMixedTranslateHistoryComponentEquiv K h C).supp ↔ d ∈ C.supp :=
    (sosMixedTranslateHistoryDefect_mem_component_iff K h C d).symm
  calc
    _ = sosComponentMemberExcessSum (sosMixedTranslateHistory K h)
          (sosMixedTranslateHistoryComponentEquiv K h C) :=
      sosComponentTotalExcess_eq_sum_memberExcess _ _
    _ = ∑ d : Interface.HistoryDefect (sosMixedTranslateHistory K h),
          if d ∈ (sosMixedTranslateHistoryComponentEquiv K h C).supp then
            sosHistoryMemberExcess (sosMixedTranslateHistory K h) d else 0 := rfl
    _ = ∑ d : Interface.HistoryDefect h,
          if e d ∈ (sosMixedTranslateHistoryComponentEquiv K h C).supp then
            sosHistoryMemberExcess (sosMixedTranslateHistory K h) (e d) else 0 := by
      symm
      exact Fintype.sum_equiv e _ _ (fun d => rfl)
    _ = ∑ d : Interface.HistoryDefect h,
          if d ∈ C.supp then sosHistoryMemberExcess h d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [hmem d]
      split_ifs
      · rw [sosMixedTranslateHistoryMemberExcess_eq]
      · rfl
    _ = sosComponentMemberExcessSum h C := rfl
    _ = sosComponentTotalExcess h C :=
      (sosComponentTotalExcess_eq_sum_memberExcess h C).symm

/-- Within one monotone reference, two lifts of the same oriented quotient face determine the
same projected lozenge. Period offsets remain in the physical quotient (Proposition 3.21 [`prop:sos-witness`]). -/
private theorem sosMixedTranslation_faceProjection_eq_of_orbit_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (q r : SurfacePlaquette φ.1)
    (horbit : Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((q.1.1, q.1.2), true) =
      Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((r.1.1, r.1.2), true)) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 q) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 r) := by
  let F := physicalFootprintReference φ hφ
  have hbase : (QuotientAddGroup.mk q.1.1 :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) =
      QuotientAddGroup.mk r.1.1 := congrArg (fun z => z.1.1) horbit
  have hnormal : q.1.2 = r.1.2 := congrArg (fun z => z.1.2) horbit
  have hperiod : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hbase
    rwa [Interface.interface_quotientPhysicalPeriods] at hmem
  have hface : ∃ γ ∈ physicalLattice n Θ₁ Θ₂,
      q.1.1 = r.1.1 + γ ∧ q.1.2 = r.1.2 := by
    refine ⟨q.1.1 - r.1.1, hperiod, ?_, hnormal⟩
    abel
  exact F.projectFace_eq_iff q r |>.2 hface

/-- The canonical periodic-tile map agrees with any oriented face in the same carrier orbit. -/
private theorem sosMixedTranslation_stackCoverTile_eq_of_face
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (t : SosStackCoverTile n Θ₁ Θ₂ φ)
    (q : Interface.OrientedReferenceFace)
    (hq : q ∈ Interface.orientedReferenceFaces φ.1)
    (horbit : Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = t.1) :
    sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t =
      projectPeriodicTile n Θ₁ Θ₂
        (surfacePlaquetteEdge φ.1
          (⟨q.1, (Interface.orientedReferenceFace_positive_of_monotone
            φ.1 hφ q hq).2⟩ : SurfacePlaquette φ.1)) := by
  let q' : SurfacePlaquette φ.1 :=
    ⟨q.1, (Interface.orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).2⟩
  have horientation : sosWitnessFaceOrientation q' = q := by
    apply Prod.ext
    · rfl
    · exact (Interface.orientedReferenceFace_positive_of_monotone
        φ.1 hφ q hq).1.symm
  have horbit' : Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (sosWitnessFaceOrientation (sosWitnessFaceLift (hφ := hφ) t)) =
      Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (sosWitnessFaceOrientation q') := by
    calc
      _ = t.1 := sosWitnessFaceLift_orbit (hφ := hφ) t
      _ = Interface.quotientOrientedFace
          (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := horbit.symm
      _ = _ := congrArg
        (Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
        horientation.symm
  simpa [q', sosStackCoverTileToPeriodicTile] using
    sosMixedTranslation_faceProjection_eq_of_orbit_eq
      (hφ := hφ) (sosWitnessFaceLift (hφ := hφ) t) q' horbit'

/-- Project a positively oriented lifted reference face to the periodic lozenge carrier. -/
noncomputable def sosMixedOrientedFacePeriodicTile
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (q : Interface.OrientedReferenceFace)
    (hq : q ∈ Interface.orientedReferenceFaces φ.1) : PeriodicTile n Θ₁ Θ₂ :=
  projectPeriodicTile n Θ₁ Θ₂
    (surfacePlaquetteEdge φ.1
      (⟨q.1, (Interface.orientedReferenceFace_positive_of_monotone
        φ.1 hφ q hq).2⟩ : SurfacePlaquette φ.1))

/-- The projected lozenge label of a face is invariant under diagonal translation. -/
theorem sosMixedTranslateOrientedFace_periodicTile_eq
    {n Θ₁ Θ₂ : ℕ+} (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (q : Interface.OrientedReferenceFace)
    (hq : q ∈ Interface.orientedReferenceFaces φ.1)
    (hq' : sosMixedTranslateOrientedFace K q ∈
      Interface.orientedReferenceFaces (sosMixedLiftTranslateReference K φ).1) :
    sosMixedOrientedFacePeriodicTile φ hφ q hq =
      sosMixedOrientedFacePeriodicTile
        (sosMixedLiftTranslateReference K φ)
        (sosMixedLiftTranslate_monotone K φ hφ)
        (sosMixedTranslateOrientedFace K q) hq' := by
  let q' := sosMixedTranslateOrientedFace K q
  let q₀ : SurfacePlaquette φ.1 :=
    ⟨q.1, (Interface.orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).2⟩
  let q₁ : SurfacePlaquette (sosMixedLiftTranslateReference K φ).1 :=
    ⟨q'.1, (Interface.orientedReferenceFace_positive_of_monotone
      (sosMixedLiftTranslateReference K φ).1
      (sosMixedLiftTranslate_monotone K φ hφ) q' hq').2⟩
  have hedge : surfacePlaquetteEdge (sosMixedLiftTranslateReference K φ).1 q₁ =
      surfacePlaquetteEdge φ.1 q₀ := by
    change plaquetteEdge q'.1.1 q'.1.2 = plaquetteEdge q.1.1 q.1.2
    exact sosMixedLiftTranslate_plaquetteEdge K q.1.1 q.1.2
  change projectPeriodicTile n Θ₁ Θ₂ _ = projectPeriodicTile n Θ₁ Θ₂ _
  simpa [sosMixedOrientedFacePeriodicTile, q₀, q₁] using
    (congrArg (projectPeriodicTile n Θ₁ Θ₂) hedge).symm

/-- Express a component tile set directly through its oriented history footprint. -/
private theorem sosStackCoverComponentPeriodicTiles_eq_faceProjection
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentPeriodicTiles h C =
      Finset.univ.filter (fun p : PeriodicTile n Θ₁ Θ₂ =>
        ∃ q, ∃ hq : q ∈ Interface.historyFootprint h C,
          sosMixedOrientedFacePeriodicTile φ hφ q
            (Interface.historyFootprint_subset h C hq) = p) := by
  classical
  ext p
  simp only [sosStackCoverComponentPeriodicTiles, Finset.mem_image,
    sosStackCoverComponentFaceTiles, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨t, ⟨q, hq, horbit⟩, rfl⟩
    refine ⟨q, hq, ?_⟩
    exact (sosMixedTranslation_stackCoverTile_eq_of_face t q
      (Interface.historyFootprint_subset h C hq) horbit).symm
  · rintro ⟨q, hq, hp⟩
    let t : SosStackCoverTile n Θ₁ Θ₂ φ :=
      ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
        ⟨q, Interface.historyFootprint_subset h C hq, rfl⟩⟩
    refine ⟨t, ⟨q, hq, rfl⟩, ?_⟩
    exact (sosMixedTranslation_stackCoverTile_eq_of_face t q
      (Interface.historyFootprint_subset h C hq) rfl).trans hp

/-- The periodic base footprint of each history component is invariant under diagonal
translation; the lifted footprint itself is carried by the common-lift face equivalence. -/
theorem sosMixedTranslateComponentPeriodicTiles_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentPeriodicTiles (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C) =
      sosStackCoverComponentPeriodicTiles h C := by
  classical
  rw [sosStackCoverComponentPeriodicTiles_eq_faceProjection,
    sosStackCoverComponentPeriodicTiles_eq_faceProjection]
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q', hq', hp⟩
    have himage : q' ∈ sosMixedTranslateOrientedFace K ''
        Interface.historyFootprint h C := by
      rw [sosMixedTranslateHistoryFootprint_eq]
      exact hq'
    rcases himage with ⟨q, hq, hqq'⟩
    subst q'
    refine ⟨q, hq, ?_⟩
    have hmove := sosMixedTranslateOrientedFace_periodicTile_eq K φ hφ q
      (Interface.historyFootprint_subset h C hq)
      (Interface.historyFootprint_subset
        (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C) hq')
    simpa [sosMixedOrientedFacePeriodicTile] using hmove.trans hp
  · rintro ⟨q, hq, hp⟩
    have hq' : sosMixedTranslateOrientedFace K q ∈
        Interface.historyFootprint (sosMixedTranslateHistory K h)
          (sosMixedTranslateHistoryComponentEquiv K h C) := by
      rw [← sosMixedTranslateHistoryFootprint_eq]
      exact ⟨q, hq, rfl⟩
    refine ⟨sosMixedTranslateOrientedFace K q, hq', ?_⟩
    have hmove := sosMixedTranslateOrientedFace_periodicTile_eq K φ hφ q
      (Interface.historyFootprint_subset h C hq)
      (Interface.historyFootprint_subset
        (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C) hq')
    simpa [sosMixedOrientedFacePeriodicTile] using hmove.symm.trans hp

/-- Reindex outer stack-cover slots and normal labels with the translated defect component. -/
noncomputable def sosMixedTranslateOuterOccurrenceEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    SosStackCoverOuterOccurrence h C ≃
      SosStackCoverOuterOccurrence (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C) := by
  let h' := sosMixedTranslateHistory K h
  let C' := sosMixedTranslateHistoryComponentEquiv K h C
  let d := sosMixedTranslateHistoryOuterDefectEquiv K h
  let s := sosMixedAxisQuotientTranslate_equiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 0 K
  let e := d.prodCongr (s.prodCongr (Equiv.refl (Fin 3)))
  change {x : Interface.HistoryOuterDefect h × AxisSquareTorus n Θ₁ Θ₂ 0 × Fin 3 //
      Sum.inl x.1 ∈ C.supp ∧ x.2.1 ∈ axisDefectStackCoverSlots x.1.1} ≃
    {y : Interface.HistoryOuterDefect h' × AxisSquareTorus n Θ₁ Θ₂ 0 × Fin 3 //
      Sum.inl y.1 ∈ C'.supp ∧ y.2.1 ∈ axisDefectStackCoverSlots y.1.1}
  apply e.subtypeEquiv
  intro x
  have hcomp : Sum.inl x.1 ∈ C.supp ↔ Sum.inl (d x.1) ∈ C'.supp := by
    simpa [d, sosMixedTranslateHistoryDefectEquiv] using
      sosMixedTranslateHistoryDefect_mem_component_iff K h C (Sum.inl x.1)
  have hslots : axisDefectStackCoverSlots (sosMixedTranslateAxisDefect K x.1.1) =
      (axisDefectStackCoverSlots x.1.1).image
        (sosMixedAxisQuotientTranslate 0 K) :=
    sosMixedTranslateAxisDefectStackCoverSlots K x.1.1
      (h.outerSupportsNonempty x.1.1 x.1.2)
  constructor
  · rintro ⟨hmem, hslot⟩
    refine ⟨hcomp.mp hmem, ?_⟩
    change s x.2.1 ∈ axisDefectStackCoverSlots
      (sosMixedTranslateAxisDefect K x.1.1)
    rw [hslots]
    exact Finset.mem_image.mpr ⟨x.2.1, hslot, rfl⟩
  · rintro ⟨hmem, hslot⟩
    refine ⟨hcomp.mpr hmem, ?_⟩
    have hslot' : s x.2.1 ∈
        (axisDefectStackCoverSlots x.1.1).image (sosMixedAxisQuotientTranslate 0 K) := by
      rw [← hslots]
      exact hslot
    rcases Finset.mem_image.mp hslot' with ⟨q, hq, hqeq⟩
    have hqeq' : q = x.2.1 := s.injective hqeq
    simpa [hqeq'] using hq

/-- Reindex inner stack-cover slots and normal labels with the translated defect component. -/
noncomputable def sosMixedTranslateInnerOccurrenceEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    SosStackCoverInnerOccurrence h C ≃
      SosStackCoverInnerOccurrence (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C) := by
  let h' := sosMixedTranslateHistory K h
  let C' := sosMixedTranslateHistoryComponentEquiv K h C
  let d := sosMixedTranslateHistoryInnerDefectEquiv K h
  let s := sosMixedAxisQuotientTranslate_equiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 1 K
  let e := d.prodCongr (s.prodCongr (Equiv.refl (Fin 3)))
  change {x : Interface.HistoryInnerDefect h × AxisSquareTorus n Θ₁ Θ₂ 1 × Fin 3 //
      Sum.inr x.1 ∈ C.supp ∧ x.2.1 ∈ axisDefectStackCoverSlots x.1.1} ≃
    {y : Interface.HistoryInnerDefect h' × AxisSquareTorus n Θ₁ Θ₂ 1 × Fin 3 //
      Sum.inr y.1 ∈ C'.supp ∧ y.2.1 ∈ axisDefectStackCoverSlots y.1.1}
  apply e.subtypeEquiv
  intro x
  have hcomp : Sum.inr x.1 ∈ C.supp ↔ Sum.inr (d x.1) ∈ C'.supp := by
    simpa [d, sosMixedTranslateHistoryDefectEquiv] using
      sosMixedTranslateHistoryDefect_mem_component_iff K h C (Sum.inr x.1)
  have hslots : axisDefectStackCoverSlots (sosMixedTranslateAxisDefect K x.1.1) =
      (axisDefectStackCoverSlots x.1.1).image
        (sosMixedAxisQuotientTranslate 1 K) :=
    sosMixedTranslateAxisDefectStackCoverSlots K x.1.1
      (h.innerSupportsNonempty x.1.1 x.1.2)
  constructor
  · rintro ⟨hmem, hslot⟩
    refine ⟨hcomp.mp hmem, ?_⟩
    change s x.2.1 ∈ axisDefectStackCoverSlots
      (sosMixedTranslateAxisDefect K x.1.1)
    rw [hslots]
    exact Finset.mem_image.mpr ⟨x.2.1, hslot, rfl⟩
  · rintro ⟨hmem, hslot⟩
    refine ⟨hcomp.mpr hmem, ?_⟩
    have hslot' : s x.2.1 ∈
        (axisDefectStackCoverSlots x.1.1).image (sosMixedAxisQuotientTranslate 1 K) := by
      rw [← hslots]
      exact hslot
    rcases Finset.mem_image.mp hslot' with ⟨q, hq, hqeq⟩
    have hqeq' : q = x.2.1 := s.injective hqeq
    simpa [hqeq'] using hq

/-- The complete outer/inner incidence index type is carried by the defect and slot maps. -/
noncomputable def sosMixedTranslateHistoryPieceIndexEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    SosStackCoverPieceIndex h C ≃
      SosStackCoverPieceIndex (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C) :=
  Equiv.sumCongr (sosMixedTranslateOuterOccurrenceEquiv K h C)
    (sosMixedTranslateInnerOccurrenceEquiv K h C)

/-- The transverse quotient coordinate of a face translates by the slot equivalence. -/
private theorem sosMixedTranslate_faceAxisSlot_eq
    {n Θ₁ Θ₂ : ℕ+} (K : ℤ) (i : Fin 3)
    (q : Interface.OrientedReferenceFace) :
    (QuotientAddGroup.mk
      (axisPlanePoint i (q.1.1 + sosMixedLiftTranslation K)) :
        AxisSquareTorus n Θ₁ Θ₂ i) =
      sosMixedAxisQuotientTranslate i K
        (QuotientAddGroup.mk (axisPlanePoint i q.1.1)) := by
  rw [axisPlanePoint_add_diagonal]
  simp [sosMixedAxisQuotientTranslate, sosMixedLiftTranslation,
    sosMixedAxisPlaneShift, QuotientAddGroup.mk_add]

/-- Occurrence face slices are covariant under translation of their history, defect, slot,
and reference. This is the exact cover-level relabelling used for the enlarged pattern. -/
theorem sosMixedTranslateOccurrenceFaces_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverPieceIndex h C) :
    sosMixedTranslateOrientedFace K '' sosStackCoverOccurrenceFaces i =
      sosStackCoverOccurrenceFaces
        (sosMixedTranslateHistoryPieceIndexEquiv K h C i) := by
  classical
  cases i with
  | inl a =>
      let τ := sosMixedTranslateOrientedFaceEquiv K
      change τ '' {q | q ∈ Interface.historyOuterFootprint h a.1.1 ∧
          q.1.2 = sosOuterPieceNormal a.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 0) = a.1.2.1} =
        sosStackCoverOccurrenceFaces
          (sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inl a))
      ext q
      constructor
      · rintro ⟨r, hr, rfl⟩
        rcases hr with ⟨hrfoot, hrnormal, hrslot⟩
        change sosMixedTranslateOrientedFace K r ∈ Interface.historyOuterFootprint
            (sosMixedTranslateHistory K h)
            (sosMixedTranslateHistoryOuterDefectEquiv K h a.1.1) ∧
          (sosMixedTranslateOrientedFace K r).1.2 = sosOuterPieceNormal a.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 0
            (sosMixedTranslateOrientedFace K r).1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 0) =
            sosMixedAxisQuotientTranslate 0 K a.1.2.1
        have hfp := sosMixedTranslateHistoryOuterFootprint_eq K h a.1.1
        have htranslated : sosMixedTranslateOrientedFace K r ∈
            sosMixedTranslateOrientedFace K '' Interface.historyOuterFootprint h a.1.1 :=
          ⟨r, hrfoot, rfl⟩
        rw [hfp] at htranslated
        refine ⟨htranslated, ?_, ?_⟩
        · simpa [sosMixedTranslateOrientedFace] using hrnormal
        · calc
            _ = sosMixedAxisQuotientTranslate 0 K
                (QuotientAddGroup.mk (axisPlanePoint 0 r.1.1)) :=
                  sosMixedTranslate_faceAxisSlot_eq K 0 r
            _ = _ := congrArg (sosMixedAxisQuotientTranslate 0 K) hrslot
      · intro hq
        change q ∈ Interface.historyOuterFootprint
            (sosMixedTranslateHistory K h)
            (sosMixedTranslateHistoryOuterDefectEquiv K h a.1.1) ∧
          q.1.2 = sosOuterPieceNormal a.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 0) =
            sosMixedAxisQuotientTranslate 0 K a.1.2.1 at hq
        rcases hq with ⟨hqfoot, hqnormal, hqslot⟩
        have htranslated : q ∈
            sosMixedTranslateOrientedFace K '' Interface.historyOuterFootprint h a.1.1 := by
          rw [sosMixedTranslateHistoryOuterFootprint_eq K h a.1.1]
          exact hqfoot
        rcases htranslated with ⟨r, hrfoot, hrq⟩
        have hqface : sosMixedTranslateOrientedFace K r = q := hrq
        have hrnormal : r.1.2 = sosOuterPieceNormal a.1.2.2 := by
          have hqnormal' := hqnormal
          rw [← hqface] at hqnormal'
          simpa [sosMixedTranslateOrientedFace] using hqnormal'
        have hrslot :
            (QuotientAddGroup.mk (axisPlanePoint 0 r.1.1) :
              AxisSquareTorus n Θ₁ Θ₂ 0) = a.1.2.1 := by
          apply (sosMixedAxisQuotientTranslate_equiv
            (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 0 K).injective
          have hfaceSlot := sosMixedTranslate_faceAxisSlot_eq
            (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) K 0 r
          have hslotq :
              (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) :
                AxisSquareTorus n Θ₁ Θ₂ 0) =
                sosMixedAxisQuotientTranslate 0 K
                  (QuotientAddGroup.mk (axisPlanePoint 0 r.1.1)) := by
            rw [← hqface]
            exact hfaceSlot
          calc
            _ = (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) :
                AxisSquareTorus n Θ₁ Θ₂ 0) := hslotq.symm
            _ = sosMixedAxisQuotientTranslate 0 K a.1.2.1 := hqslot
        exact ⟨r, ⟨hrfoot, hrnormal, hrslot⟩, hqface⟩
  | inr a =>
      let τ := sosMixedTranslateOrientedFaceEquiv K
      change τ '' {q | q ∈ Interface.historyInnerFootprint h a.1.1 ∩
          Interface.orientedReferenceFaces φ.1 ∧
          q.1.2 = sosInnerPieceNormal a.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 1) = a.1.2.1} =
        sosStackCoverOccurrenceFaces
          (sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inr a))
      ext q
      constructor
      · rintro ⟨r, hr, rfl⟩
        rcases hr with ⟨⟨hrfoot, hrref⟩, hrnormal, hrslot⟩
        change sosMixedTranslateOrientedFace K r ∈ Interface.historyInnerFootprint
            (sosMixedTranslateHistory K h)
            (sosMixedTranslateHistoryInnerDefectEquiv K h a.1.1) ∩
          Interface.orientedReferenceFaces
            (sosMixedLiftTranslateReference K φ).1 ∧
          (sosMixedTranslateOrientedFace K r).1.2 = sosInnerPieceNormal a.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 1
            (sosMixedTranslateOrientedFace K r).1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 1) =
            sosMixedAxisQuotientTranslate 1 K a.1.2.1
        have hfp := sosMixedTranslateHistoryInnerFootprint_eq K h a.1.1
        have htranslatedFoot : sosMixedTranslateOrientedFace K r ∈
            sosMixedTranslateOrientedFace K '' Interface.historyInnerFootprint h a.1.1 :=
          ⟨r, hrfoot, rfl⟩
        rw [hfp] at htranslatedFoot
        have href := sosMixedLiftTranslate_orientedReferenceFaces K φ.1
        have htranslatedRef : sosMixedTranslateOrientedFace K r ∈
            sosMixedTranslateOrientedFace K '' Interface.orientedReferenceFaces φ.1 :=
          ⟨r, hrref, rfl⟩
        rw [href] at htranslatedRef
        change sosMixedTranslateOrientedFace K r ∈
          Interface.orientedReferenceFaces
            (sosMixedLiftTranslateReference K φ).1 at htranslatedRef
        refine ⟨⟨htranslatedFoot, htranslatedRef⟩, ?_, ?_⟩
        · simpa [sosMixedTranslateOrientedFace] using hrnormal
        · calc
            _ = sosMixedAxisQuotientTranslate 1 K
                (QuotientAddGroup.mk (axisPlanePoint 1 r.1.1)) :=
                  sosMixedTranslate_faceAxisSlot_eq K 1 r
            _ = _ := congrArg (sosMixedAxisQuotientTranslate 1 K) hrslot
      · intro hq
        change q ∈ Interface.historyInnerFootprint
            (sosMixedTranslateHistory K h)
            (sosMixedTranslateHistoryInnerDefectEquiv K h a.1.1) ∩
          Interface.orientedReferenceFaces
            (sosMixedLiftTranslateReference K φ).1 ∧
          q.1.2 = sosInnerPieceNormal a.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 1) =
            sosMixedAxisQuotientTranslate 1 K a.1.2.1 at hq
        rcases hq with ⟨⟨hqfoot, hqref⟩, hqnormal, hqslot⟩
        have htranslatedFoot : q ∈
            sosMixedTranslateOrientedFace K '' Interface.historyInnerFootprint h a.1.1 := by
          rw [sosMixedTranslateHistoryInnerFootprint_eq K h a.1.1]
          exact hqfoot
        rcases htranslatedFoot with ⟨r, hrfoot, hrq⟩
        have hqface : sosMixedTranslateOrientedFace K r = q := hrq
        have hrref : r ∈ Interface.orientedReferenceFaces φ.1 := by
          have himage := sosMixedLiftTranslate_orientedReferenceFaces K φ.1
          have htranslated : q ∈ sosMixedTranslateOrientedFace K ''
              Interface.orientedReferenceFaces φ.1 := by
            change q ∈ Interface.orientedReferenceFaces
              (sosMixedLiftTranslateConfiguration K φ.1) at hqref
            rw [himage]
            exact hqref
          rcases htranslated with ⟨r', hr', heq⟩
          have hrr' : r' = r := τ.injective (heq.trans hqface.symm)
          exact hrr' ▸ hr'
        have hrnormal : r.1.2 = sosInnerPieceNormal a.1.2.2 := by
          have hqnormal' := hqnormal
          rw [← hqface] at hqnormal'
          simpa [sosMixedTranslateOrientedFace] using hqnormal'
        have hrslot :
            (QuotientAddGroup.mk (axisPlanePoint 1 r.1.1) :
              AxisSquareTorus n Θ₁ Θ₂ 1) = a.1.2.1 := by
          apply (sosMixedAxisQuotientTranslate_equiv
            (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 1 K).injective
          have hfaceSlot := sosMixedTranslate_faceAxisSlot_eq
            (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) K 1 r
          have hslotq :
              (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) :
                AxisSquareTorus n Θ₁ Θ₂ 1) =
                sosMixedAxisQuotientTranslate 1 K
                  (QuotientAddGroup.mk (axisPlanePoint 1 r.1.1)) := by
            rw [← hqface]
            exact hfaceSlot
          calc
            _ = (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) :
                AxisSquareTorus n Θ₁ Θ₂ 1) := hslotq.symm
            _ = sosMixedAxisQuotientTranslate 1 K a.1.2.1 := hqslot
        exact ⟨r, ⟨⟨hrfoot, hrref⟩, hrnormal, hrslot⟩, hqface⟩

/-- The projected tiles of one occurrence are exactly the projections of its oriented faces. -/
private theorem sosMixedOccurrenceFaces_subset_reference
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ}
    {C : (Interface.historyOverlapGraph h).ConnectedComponent}
    (i : SosStackCoverPieceIndex h C) :
    sosStackCoverOccurrenceFaces i ⊆ Interface.orientedReferenceFaces φ.1 := by
  intro q hq
  cases i with
  | inl a => exact hq.1.1
  | inr a => exact hq.1.2

private theorem sosMixedOccurrenceTiles_image_eq_faceProjection
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ}
    {C : (Interface.historyOverlapGraph h).ConnectedComponent}
    (i : SosStackCoverPieceIndex h C) :
    (sosStackCoverOccurrenceTiles i).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      Finset.univ.filter (fun p : PeriodicTile n Θ₁ Θ₂ =>
        ∃ q, ∃ hq : q ∈ sosStackCoverOccurrenceFaces i,
          sosMixedOrientedFacePeriodicTile φ hφ q
            (sosMixedOccurrenceFaces_subset_reference i hq) = p) := by
  classical
  ext p
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    rcases hp with ⟨t, ht, htp⟩
    unfold sosStackCoverOccurrenceTiles at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨q, hq, horbit⟩
    subst p
    refine ⟨q, hq, ?_⟩
    exact (sosMixedTranslation_stackCoverTile_eq_of_face t q
      (sosMixedOccurrenceFaces_subset_reference i hq) horbit).symm
  · rintro ⟨q, hq, hp⟩
    have hqref : q ∈ Interface.orientedReferenceFaces φ.1 :=
      sosMixedOccurrenceFaces_subset_reference i hq
    let t : SosStackCoverTile n Θ₁ Θ₂ φ :=
      ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
        ⟨q, hqref, rfl⟩⟩
    have ht : t ∈ sosStackCoverOccurrenceTiles i := by
      unfold sosStackCoverOccurrenceTiles
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q, hq, rfl⟩
    refine ⟨t, ht, ?_⟩
    exact (sosMixedTranslation_stackCoverTile_eq_of_face t q hqref rfl).trans hp

/-- The quotient tile set of each normal-and-slot slice is fixed by diagonal translation. -/
theorem sosMixedTranslateOccurrencePeriodicTiles_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverPieceIndex h C) :
    (sosStackCoverOccurrenceTiles i).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      (sosStackCoverOccurrenceTiles
        (sosMixedTranslateHistoryPieceIndexEquiv K h C i)).image
        (sosStackCoverTileToPeriodicTile
          (φ := sosMixedLiftTranslateReference K φ)
          (hφ := sosMixedLiftTranslate_monotone K φ hφ)) := by
  classical
  rw [sosMixedOccurrenceTiles_image_eq_faceProjection,
    sosMixedOccurrenceTiles_image_eq_faceProjection]
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq, hp⟩
    have hqref : q ∈ Interface.orientedReferenceFaces φ.1 :=
      sosMixedOccurrenceFaces_subset_reference i hq
    have hq' : sosMixedTranslateOrientedFace K q ∈
        sosStackCoverOccurrenceFaces
          (sosMixedTranslateHistoryPieceIndexEquiv K h C i) := by
      rw [← sosMixedTranslateOccurrenceFaces_eq]
      exact ⟨q, hq, rfl⟩
    have hq'ref : sosMixedTranslateOrientedFace K q ∈
        Interface.orientedReferenceFaces
          (sosMixedLiftTranslateReference K φ).1 :=
      sosMixedOccurrenceFaces_subset_reference
        (sosMixedTranslateHistoryPieceIndexEquiv K h C i) hq'
    refine ⟨sosMixedTranslateOrientedFace K q, hq', ?_⟩
    have hmove := sosMixedTranslateOrientedFace_periodicTile_eq K φ hφ q hqref hq'ref
    exact hmove.symm.trans hp
  · rintro ⟨q', hq', hp⟩
    have hq'face : q' ∈
        sosMixedTranslateOrientedFace K '' sosStackCoverOccurrenceFaces i := by
      rw [sosMixedTranslateOccurrenceFaces_eq]
      exact hq'
    rcases hq'face with ⟨q, hq, hqq'⟩
    have hqref : q ∈ Interface.orientedReferenceFaces φ.1 :=
      sosMixedOccurrenceFaces_subset_reference i hq
    have hq'ref : q' ∈ Interface.orientedReferenceFaces
        (sosMixedLiftTranslateReference K φ).1 :=
      sosMixedOccurrenceFaces_subset_reference
        (sosMixedTranslateHistoryPieceIndexEquiv K h C i) hq'
    have hqτref : sosMixedTranslateOrientedFace K q ∈ Interface.orientedReferenceFaces
        (sosMixedLiftTranslateReference K φ).1 := by
      rw [hqq']
      exact hq'ref
    have hmove := sosMixedTranslateOrientedFace_periodicTile_eq K φ hφ q hqref hqτref
    have hmove' : sosMixedOrientedFacePeriodicTile φ hφ q hqref =
        sosMixedOrientedFacePeriodicTile
          (sosMixedLiftTranslateReference K φ)
          (sosMixedLiftTranslate_monotone K φ hφ) q' hq'ref := by
      cases hqq'
      exact hmove
    have hp' : sosMixedOrientedFacePeriodicTile φ hφ q hqref = p := by
      calc
        _ = sosMixedOrientedFacePeriodicTile
            (sosMixedLiftTranslateReference K φ)
            (sosMixedLiftTranslate_monotone K φ hφ)
            q' hq'ref := hmove'
        _ = p := by simpa [hqq'] using hp
    exact ⟨q, hq, hp'⟩

/-- A finite image is nonempty exactly when its source is nonempty. -/
theorem sosMixedFinsetImage_nonempty_iff {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) : (s.image f).Nonempty ↔ s.Nonempty := by
  constructor
  · rintro ⟨b, hb⟩
    rcases Finset.mem_image.mp hb with ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩

/-- Reindex the nonempty outer occurrence slices. The projected tile equality is the
translation invariant that preserves the actual-index predicate. -/
noncomputable def sosMixedTranslateActualOuterPieceIndexEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    SosStackCoverActualOuterPieceIndex h C ≃
      SosStackCoverActualOuterPieceIndex (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C) := by
  let e := sosMixedTranslateOuterOccurrenceEquiv K h C
  apply e.subtypeEquiv
  intro i
  have himage := sosMixedTranslateOccurrencePeriodicTiles_eq K h C (Sum.inl i)
  have hnonempty :
      (sosStackCoverOccurrenceTiles (Sum.inl i)).Nonempty ↔
        (sosStackCoverOccurrenceTiles
          (sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inl i))).Nonempty := by
    have himageNonempty :
        ((sosStackCoverOccurrenceTiles (Sum.inl i)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).Nonempty ↔
        ((sosStackCoverOccurrenceTiles
          (sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inl i))).image
          (sosStackCoverTileToPeriodicTile
            (φ := sosMixedLiftTranslateReference K φ)
            (hφ := sosMixedLiftTranslate_monotone K φ hφ))).Nonempty := by
      rw [himage]
    calc
      (sosStackCoverOccurrenceTiles (Sum.inl i)).Nonempty ↔ _ :=
        (sosMixedFinsetImage_nonempty_iff
          (sosStackCoverOccurrenceTiles (Sum.inl i))
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).symm
      _ ↔ _ := himageNonempty
      _ ↔ (sosStackCoverOccurrenceTiles
          (sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inl i))).Nonempty :=
        sosMixedFinsetImage_nonempty_iff
          (sosStackCoverOccurrenceTiles
            (sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inl i)))
          (sosStackCoverTileToPeriodicTile
            (φ := sosMixedLiftTranslateReference K φ)
            (hφ := sosMixedLiftTranslate_monotone K φ hφ))
  change (sosStackCoverOccurrenceTiles (Sum.inl i)).Nonempty ↔
    (sosStackCoverOccurrenceTiles
      (Sum.inl (e i))).Nonempty
  have he : sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inl i) =
      Sum.inl (e i) := rfl
  rw [he] at hnonempty
  exact hnonempty

/-- Reindex the nonempty inner occurrence slices. -/
noncomputable def sosMixedTranslateActualInnerPieceIndexEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    SosStackCoverActualInnerPieceIndex h C ≃
      SosStackCoverActualInnerPieceIndex (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C) := by
  let e := sosMixedTranslateInnerOccurrenceEquiv K h C
  apply e.subtypeEquiv
  intro i
  have himage := sosMixedTranslateOccurrencePeriodicTiles_eq K h C (Sum.inr i)
  have hnonempty :
      (sosStackCoverOccurrenceTiles (Sum.inr i)).Nonempty ↔
        (sosStackCoverOccurrenceTiles
          (sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inr i))).Nonempty := by
    have himageNonempty :
        ((sosStackCoverOccurrenceTiles (Sum.inr i)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).Nonempty ↔
        ((sosStackCoverOccurrenceTiles
          (sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inr i))).image
          (sosStackCoverTileToPeriodicTile
            (φ := sosMixedLiftTranslateReference K φ)
            (hφ := sosMixedLiftTranslate_monotone K φ hφ))).Nonempty := by
      rw [himage]
    calc
      (sosStackCoverOccurrenceTiles (Sum.inr i)).Nonempty ↔ _ :=
        (sosMixedFinsetImage_nonempty_iff
          (sosStackCoverOccurrenceTiles (Sum.inr i))
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).symm
      _ ↔ _ := himageNonempty
      _ ↔ (sosStackCoverOccurrenceTiles
          (sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inr i))).Nonempty :=
        sosMixedFinsetImage_nonempty_iff
          (sosStackCoverOccurrenceTiles
            (sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inr i)))
          (sosStackCoverTileToPeriodicTile
            (φ := sosMixedLiftTranslateReference K φ)
            (hφ := sosMixedLiftTranslate_monotone K φ hφ))
  change (sosStackCoverOccurrenceTiles (Sum.inr i)).Nonempty ↔
    (sosStackCoverOccurrenceTiles
      (Sum.inr (e i))).Nonempty
  have he : sosMixedTranslateHistoryPieceIndexEquiv K h C (Sum.inr i) =
      Sum.inr (e i) := rfl
  rw [he] at hnonempty
  exact hnonempty

/-- The actual retained outer/inner piece indices reindex with the translated history. -/
noncomputable def sosMixedTranslateActualPieceIndexEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    SosStackCoverActualPieceIndex h C ≃
      SosStackCoverActualPieceIndex (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C) :=
  Equiv.sumCongr (sosMixedTranslateActualOuterPieceIndexEquiv K h C)
    (sosMixedTranslateActualInnerPieceIndexEquiv K h C)

/-- Every selected singleton or straight row is unchanged under the translated actual-index
equivalence. The slice equality identifies the witness predicate and the translated reference
has the same quotient plaquette image (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedTranslateActualPieceRow_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) :
    sosStackCoverComponentPeriodicPieces h C i =
      sosStackCoverComponentPeriodicPieces (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C)
        (sosMixedTranslateActualPieceIndexEquiv K h C i) := by
  classical
  cases i with
  | inl o =>
      let o' := sosMixedTranslateActualOuterPieceIndexEquiv K h C o
      have hT :
          (sosStackCoverOccurrenceTiles
            (sosStackCoverActualPieceCandidate (Sum.inl o))).image
              (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
            (sosStackCoverOccurrenceTiles
              (sosStackCoverActualPieceCandidate (Sum.inl o'))).image
                (sosStackCoverTileToPeriodicTile
                  (φ := sosMixedLiftTranslateReference K φ)
                  (hφ := sosMixedLiftTranslate_monotone K φ hφ)) := by
        have hcand : sosStackCoverActualPieceCandidate (Sum.inl o') =
            sosMixedTranslateHistoryPieceIndexEquiv K h C
              (sosStackCoverActualPieceCandidate (Sum.inl o)) := rfl
        rw [hcand]
        exact sosMixedTranslateOccurrencePeriodicTiles_eq K h C
          (sosStackCoverActualPieceCandidate (Sum.inl o))
      have hreference : ∀ e : HexVertex × HexVertex,
          projectPeriodicTile n Θ₁ Θ₂ e ∈
            (sosStackCoverOccurrenceTiles
              (sosStackCoverActualPieceCandidate (Sum.inl o))).image
              (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) →
          (e ∈ surfacePlaquetteImage φ.1 ↔
            e ∈ surfacePlaquetteImage (sosMixedLiftTranslateReference K φ).1) := by
        intro e he
        have himage := sosMixedLiftTranslate_surfacePlaquetteImage K φ.1
        change (e ∈ surfacePlaquetteImage φ.1) ↔
          e ∈ surfacePlaquetteImage
            (sosMixedLiftTranslateConfiguration K φ.1)
        rw [himage]
      exact sosMixedStackCoverActualPieceRow_eq_of_data_eq
        h (sosMixedTranslateHistory K h) C
        (sosMixedTranslateHistoryComponentEquiv K h C)
        (Sum.inl o) (Sum.inl o') hT hreference
  | inr o =>
      let o' := sosMixedTranslateActualInnerPieceIndexEquiv K h C o
      have hT :
          (sosStackCoverOccurrenceTiles
            (sosStackCoverActualPieceCandidate (Sum.inr o))).image
              (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
            (sosStackCoverOccurrenceTiles
              (sosStackCoverActualPieceCandidate (Sum.inr o'))).image
                (sosStackCoverTileToPeriodicTile
                  (φ := sosMixedLiftTranslateReference K φ)
                  (hφ := sosMixedLiftTranslate_monotone K φ hφ)) := by
        have hcand : sosStackCoverActualPieceCandidate (Sum.inr o') =
            sosMixedTranslateHistoryPieceIndexEquiv K h C
              (sosStackCoverActualPieceCandidate (Sum.inr o)) := rfl
        rw [hcand]
        exact sosMixedTranslateOccurrencePeriodicTiles_eq K h C
          (sosStackCoverActualPieceCandidate (Sum.inr o))
      have hreference : ∀ e : HexVertex × HexVertex,
          projectPeriodicTile n Θ₁ Θ₂ e ∈
            (sosStackCoverOccurrenceTiles
              (sosStackCoverActualPieceCandidate (Sum.inr o))).image
              (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) →
          (e ∈ surfacePlaquetteImage φ.1 ↔
            e ∈ surfacePlaquetteImage (sosMixedLiftTranslateReference K φ).1) := by
        intro e he
        have himage := sosMixedLiftTranslate_surfacePlaquetteImage K φ.1
        change (e ∈ surfacePlaquetteImage φ.1) ↔
          e ∈ surfacePlaquetteImage
            (sosMixedLiftTranslateConfiguration K φ.1)
        rw [himage]
      exact sosMixedStackCoverActualPieceRow_eq_of_data_eq
        h (sosMixedTranslateHistory K h) C
        (sosMixedTranslateHistoryComponentEquiv K h C)
        (Sum.inr o) (Sum.inr o') hT hreference

/-- The range of chosen stack-cover pieces is unchanged by diagonal translation. -/
theorem sosMixedTranslateComponentPieces_range_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Set.range (sosStackCoverComponentPeriodicPieces h C) =
      Set.range (sosStackCoverComponentPeriodicPieces
        (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C)) := by
  ext P
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨sosMixedTranslateActualPieceIndexEquiv K h C i,
      (sosMixedTranslateActualPieceRow_eq K h C i).symm⟩
  · rintro ⟨j, hj⟩
    let i := (sosMixedTranslateActualPieceIndexEquiv K h C).symm j
    have hrow := sosMixedTranslateActualPieceRow_eq K h C i
    have heq : sosMixedTranslateActualPieceIndexEquiv K h C i = j :=
      (sosMixedTranslateActualPieceIndexEquiv K h C).apply_symm_apply j
    exact ⟨i, hrow.trans (heq ▸ hj)⟩

/-- Every enlarged component pattern is invariant under diagonal history translation. The
high branch follows from footprint/excess invariance. In the low branch, the row range is
reindexed and the projected periodic stack enlargement is unchanged. -/
theorem sosMixedTranslateEnlargedComponentPattern_eq
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    sosEnlargedComponentPattern S h C =
      sosEnlargedComponentPattern S (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryComponentEquiv K h C) := by
  classical
  let h' := sosMixedTranslateHistory K h
  let C' := sosMixedTranslateHistoryComponentEquiv K h C
  have hTiles : sosStackCoverComponentPeriodicTiles h' C' =
      sosStackCoverComponentPeriodicTiles h C :=
    sosMixedTranslateComponentPeriodicTiles_eq K h C
  have hExcess : sosComponentTotalExcess h' C' =
      sosComponentTotalExcess h C :=
    sosMixedTranslateComponentTotalExcess_eq K h C
  have hPieces : Set.range (sosStackCoverComponentPeriodicPieces h C) =
      Set.range (sosStackCoverComponentPeriodicPieces h' C') :=
    sosMixedTranslateComponentPieces_range_eq K h C
  by_cases hhigh :
      ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
        sosComponentTotalExcess h C
  · have hhigh' :
        ((sosStackCoverComponentPeriodicTiles h' C').card : ℝ) / Real.sqrt β ≤
          sosComponentTotalExcess h' C' := by
      simpa [hTiles, hExcess] using hhigh
    unfold sosEnlargedComponentPattern
    rw [dif_pos hhigh, dif_pos hhigh', hTiles]
  · have hlow : sosComponentTotalExcess h C <
        ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β :=
      lt_of_not_ge hhigh
    have hlow' : sosComponentTotalExcess h' C' <
        ((sosStackCoverComponentPeriodicTiles h' C').card : ℝ) / Real.sqrt β := by
      simpa [hTiles, hExcess] using hlow
    have hleft := sosEnlargedComponentPattern_eq_periodicStackEnlargement_of_lowExcess
      S h C hlow
    have hright := sosEnlargedComponentPattern_eq_periodicStackEnlargement_of_lowExcess
      S h' C' hlow'
    have hpieces := periodicStackEnlargement_eq_of_pieceRange_eq
      (surfacePlaquetteImage (sosMixedLiftTranslateReference K φ).1)
      (sosStackCoverComponentPeriodicTiles h C)
      (sosStackCoverComponentPeriodicPieces h C)
      (sosStackCoverComponentPeriodicPieces h' C') hPieces
      (historyLength β) (historyRadius β)
    have hstack := sosMixedTranslate_periodicStackEnlargement_eq K φ
      (sosStackCoverComponentPeriodicTiles h C)
      (sosStackCoverComponentPeriodicPieces h C)
      (historyLength β) (historyRadius β)
    apply Finset.coe_injective
    calc
      (sosEnlargedComponentPattern S h C : Set (PeriodicTile n Θ₁ Θ₂)) =
          periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.1)
            (sosStackCoverComponentPeriodicTiles h C)
            (sosStackCoverComponentPeriodicPieces h C)
            (historyLength β) (historyRadius β) := hleft
      _ = periodicStackEnlargement n Θ₁ Θ₂
            (surfacePlaquetteImage (sosMixedLiftTranslateReference K φ).1)
            (sosStackCoverComponentPeriodicTiles h C)
            (sosStackCoverComponentPeriodicPieces h C)
            (historyLength β) (historyRadius β) := hstack.symm
      _ = periodicStackEnlargement n Θ₁ Θ₂
            (surfacePlaquetteImage (sosMixedLiftTranslateReference K φ).1)
            (sosStackCoverComponentPeriodicTiles h' C')
            (sosStackCoverComponentPeriodicPieces h' C')
            (historyLength β) (historyRadius β) := by
              rw [hTiles]
              exact hpieces
      _ = (sosEnlargedComponentPattern S h' C' : Set _) := hright.symm

/-- The enlarged overlap graph is carried by the component translation equivalence. -/
noncomputable def sosMixedTranslateEnlargedOverlapGraphIso
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosEnlargedOverlapGraph S h ≃g
      sosEnlargedOverlapGraph S (sosMixedTranslateHistory K h) := by
  let e := sosMixedTranslateHistoryComponentEquiv K h
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro C D
  change e C ≠ e D ∧
      (sosEnlargedComponentPattern S (sosMixedTranslateHistory K h) (e C) ∩
        sosEnlargedComponentPattern S (sosMixedTranslateHistory K h) (e D)).Nonempty ↔
    C ≠ D ∧
      (sosEnlargedComponentPattern S h C ∩
        sosEnlargedComponentPattern S h D).Nonempty
  have hpatterns :
      (sosEnlargedComponentPattern S h C ∩
        sosEnlargedComponentPattern S h D).Nonempty ↔
      (sosEnlargedComponentPattern S (sosMixedTranslateHistory K h) (e C) ∩
        sosEnlargedComponentPattern S (sosMixedTranslateHistory K h) (e D)).Nonempty := by
    rw [sosMixedTranslateEnlargedComponentPattern_eq S K h C,
      sosMixedTranslateEnlargedComponentPattern_eq S K h D]
  rw [e.injective.ne_iff, hpatterns.symm]

/-- The enlarged component unions agree after reindexing their connected components. -/
theorem sosMixedTranslateEnlargedHistoryUnion_eq
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosEnlargedHistoryUnion S (sosMixedTranslateHistory K h) =
      sosEnlargedHistoryUnion S h := by
  classical
  let e := sosMixedTranslateHistoryComponentEquiv K h
  ext t
  constructor
  · intro ht
    rcases Set.mem_iUnion.mp ht with ⟨C', htC'⟩
    let C := e.symm C'
    have hC : e C = C' := e.apply_symm_apply C'
    have hmem : t ∈ sosEnlargedComponentPattern S h C := by
      have hpat := sosMixedTranslateEnlargedComponentPattern_eq S K h C
      rw [← hC] at htC'
      rw [hpat]
      exact htC'
    exact Set.mem_iUnion.mpr ⟨C, hmem⟩
  · intro ht
    rcases Set.mem_iUnion.mp ht with ⟨C, htC⟩
    have hmem : t ∈ sosEnlargedComponentPattern S
        (sosMixedTranslateHistory K h) (e C) := by
      rw [← sosMixedTranslateEnlargedComponentPattern_eq S K h C]
      exact htC
    exact Set.mem_iUnion.mpr ⟨e C, hmem⟩

/-- The total area of high-excess base components is invariant under history translation. -/
theorem sosMixedTranslateHighExcessFootprintSize_eq
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (K : ℤ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosEnlargedHighExcessFootprintSize β (sosMixedTranslateHistory K h) =
      sosEnlargedHighExcessFootprintSize β h := by
  classical
  let e := sosMixedTranslateHistoryComponentEquiv K h
  let f (C : (historyOverlapGraph (sosMixedTranslateHistory K h)).ConnectedComponent) : ℝ :=
    if ((sosStackCoverComponentPeriodicTiles (sosMixedTranslateHistory K h) C).card : ℝ) /
        Real.sqrt β ≤
        sosComponentTotalExcess (sosMixedTranslateHistory K h) C then
      (sosStackCoverComponentPeriodicTiles (sosMixedTranslateHistory K h) C).card
    else 0
  unfold sosEnlargedHighExcessFootprintSize
  calc
    _ = ∑ C : (historyOverlapGraph h).ConnectedComponent, f (e C) := by
      exact (Equiv.sum_comp e f).symm
    _ = (↑(∑ C : (historyOverlapGraph h).ConnectedComponent,
        if ((sosStackCoverComponentPeriodicTiles (sosMixedTranslateHistory K h)
              (e C)).card : ℝ) /
              Real.sqrt β ≤
            sosComponentTotalExcess (sosMixedTranslateHistory K h)
              (e C) then
          (sosStackCoverComponentPeriodicTiles (sosMixedTranslateHistory K h)
              (e C)).card else 0 : ℕ) : ℝ) := by
      simp [f, e, Nat.cast_sum]
    _ = (↑(∑ C : (historyOverlapGraph h).ConnectedComponent,
        if ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
            sosComponentTotalExcess h C then
          (sosStackCoverComponentPeriodicTiles h C).card else 0 : ℕ) : ℝ) := by
      congr 1
      apply Fintype.sum_congr
      intro C
      have htiles := sosMixedTranslateComponentPeriodicTiles_eq K h C
      have hexcess := sosMixedTranslateComponentTotalExcess_eq K h C
      rw [htiles, hexcess]
    _ = sosEnlargedHighExcessFootprintSize β h := by
      simp [sosEnlargedHighExcessFootprintSize]

/-- The thin predicate is preserved by the component equivalence and the high-excess test. -/
theorem sosMixedTranslateSummandIsThin_iff
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (K : ℤ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedSummandIsThin β (sosMixedTranslateHistory K h) P ↔
      sosEnlargedSummandIsThin β h P := by
  change historyThinThreshold β * (P.card : ℝ) ≤
      sosEnlargedHighExcessFootprintSize β (sosMixedTranslateHistory K h) ↔
    historyThinThreshold β * (P.card : ℝ) ≤ sosEnlargedHighExcessFootprintSize β h
  rw [sosMixedTranslateHighExcessFootprintSize_eq K h]

/-- The enlarged connectedness and union tests are invariant under translation. -/
theorem sosMixedTranslateSummandIncluded_iff
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedSummandIncluded S (sosMixedTranslateHistory K h) P ↔
      sosEnlargedSummandIncluded S h P := by
  have e := sosMixedTranslateEnlargedOverlapGraphIso S K h
  have hconnected :
      SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ↔
        SosEnlargedGraphConnected
          (sosEnlargedOverlapGraph S (sosMixedTranslateHistory K h)) := by
    unfold SosEnlargedGraphConnected
    constructor
    · rintro ⟨⟨C⟩, hconn⟩
      refine ⟨⟨e C⟩, ?_⟩
      exact e.connected_iff.mp hconn
    · rintro ⟨⟨C⟩, hconn⟩
      refine ⟨⟨e.symm C⟩, ?_⟩
      exact e.connected_iff.mpr hconn
  unfold sosEnlargedSummandIncluded
  rw [hconnected, sosMixedTranslateEnlargedHistoryUnion_eq S K h]

/-- The full, thin, and fat enlarged coefficient sums are invariant under diagonal translation.
The proof reindexes histories by the translation Equiv after preserving their component tests. -/
theorem sosMixedTranslateEnlargedCoefficients_eq
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1)
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedCoefficients (φ := sosMixedLiftTranslateReference K φ)
        (hφ := sosMixedLiftTranslate_monotone K φ hφ) S P ∧
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedThinCoefficient (φ := sosMixedLiftTranslateReference K φ)
        (hφ := sosMixedLiftTranslate_monotone K φ hφ) S P ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedFatCoefficient (φ := sosMixedLiftTranslateReference K φ)
        (hφ := sosMixedLiftTranslate_monotone K φ hφ) S P := by
  exact sosMixedTranslateEnlargedCoefficients_eq_of_tests_eq K φ hφ S P
    (fun h => sosMixedTranslateSummandIncluded_iff S K h P)
    (fun h => sosMixedTranslateSummandIsThin_iff K h P)

end
end TiltedIsing.Impl.Sos

end
