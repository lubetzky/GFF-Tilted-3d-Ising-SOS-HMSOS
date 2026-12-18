-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMixedEnvelopesTransport
public import TiltedIsing.Impl.Sos.MixedEnvelopesNode
public import TiltedIsing.Impl.RG.PeriodicLocalityClosure
public import TiltedIsing.Impl.Erasure.StepsSymmetry

import TiltedIsing.Impl.Sos.MixedEnvelopesWitnessReindex

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

local instance sosMixedLocalityBoundTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

theorem sosMixed_stackCoverSlots_eq_of_support_eq
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ ψ : Cube → Bool}
    {d : AxisTorusDefect n Θ₁ Θ₂ i φ}
    {e : AxisTorusDefect n Θ₁ Θ₂ i ψ}
    (hs : d.support = e.support) :
    axisDefectStackCoverSlots d = axisDefectStackCoverSlots e := by
  unfold axisDefectStackCoverSlots
  simp only [hs]

/-- The occurrence index map induced by the proved transport of a one-component history.
Defect supports, transverse slots, and normal labels are preserved. -/
noncomputable def sosMixedComponentOccurrenceIndexTransport
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (i : SosStackCoverPieceIndex X.history X.component) :
    SosStackCoverPieceIndex
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP)
      ((sosPositiveLocality_historyOverlapGraphIso
        (hφ := hφ) (hψ := hψ) X P hfoot hψP).connectedComponentEquiv X.component) := by
  cases i with
  | inl o =>
      let a' := sosPositiveLocality_outerHistoryDefectMap
        (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1
      have hmem := sosPositiveLocality_historyDefectEquiv_mem_component
        (hφ := hφ) (hψ := hψ) X P hfoot hψP (Sum.inl o.1.1)
      have hslot : o.1.2.1 ∈ axisDefectStackCoverSlots a'.1 := by
        change o.1.2.1 ∈ axisDefectStackCoverSlots
          (sosPositiveLocality_outerDefectTransport
            (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1)
        rw [sosMixed_stackCoverSlots_eq_of_support_eq
          (sosPositiveLocality_outerDefectTransport_support
            (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1)]
        exact o.2.2
      refine Sum.inl ⟨(a', o.1.2.1, o.1.2.2), ?_⟩
      change Sum.inl (sosPositiveLocality_outerHistoryDefectEquiv
        (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1) ∈ _ at hmem
      rw [sosPositiveLocality_outerHistoryDefectEquiv_apply] at hmem
      exact ⟨hmem, hslot⟩
  | inr o =>
      let g' := sosPositiveLocality_innerHistoryDefectMap
        (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1
      have hmem := sosPositiveLocality_historyDefectEquiv_mem_component
        (hφ := hφ) (hψ := hψ) X P hfoot hψP (Sum.inr o.1.1)
      have hslot : o.1.2.1 ∈ axisDefectStackCoverSlots g'.1 := by
        change o.1.2.1 ∈ axisDefectStackCoverSlots
          (sosPositiveLocality_innerDefectTransport
            (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1
            (X.allDefectsInComponent (Sum.inr o.1.1)))
        rw [sosMixed_stackCoverSlots_eq_of_support_eq
          (sosPositiveLocality_innerDefectTransport_support
            (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1
            (X.allDefectsInComponent (Sum.inr o.1.1)))]
        exact o.2.2
      refine Sum.inr ⟨(g', o.1.2.1, o.1.2.2), ?_⟩
      change Sum.inr (sosPositiveLocality_innerHistoryDefectEquiv
        (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1) ∈ _ at hmem
      rw [sosPositiveLocality_innerHistoryDefectEquiv_apply] at hmem
      exact ⟨hmem, hslot⟩

/-- Inner occurrence faces are determined by the transported defect footprint and its local
reference columns (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
private theorem sosMixedInnerOccurrenceFaces_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (g : HistoryInnerDefect X.history)
    (g' : HistoryInnerDefect
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP))
    (hgMap : g' = sosPositiveLocality_innerHistoryDefectMap
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g) :
    (fun q : OrientedReferenceFace =>
      q ∈ historyInnerFootprint X.history g ∩ orientedReferenceFaces φ.1) =
    (fun q : OrientedReferenceFace =>
      q ∈ historyInnerFootprint
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP) g' ∩ orientedReferenceFaces ψ.1) := by
  have hinner : historyInnerFootprint X.history g =
      historyInnerFootprint
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP) g' := by
    rw [hgMap]
    exact sosPositiveLocality_innerFootprint_eq
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g
  have href := sosPositiveLocality_innerReferenceEq_of_componentPattern
    (hφ := hφ) (hψ := hψ) X P hfoot hψP g
    (X.allDefectsInComponent (Sum.inr g))
  funext q
  apply propext
  constructor
  · rintro ⟨hqInner, hqφ⟩
    have hface : q ∈ orientedReferenceFaces φ.1 ↔
        q ∈ orientedReferenceFaces ψ.1 :=
      Interface.orientedReferenceFaces_mem_congr φ.1 ψ.1 q
        (href q.1.1 hqInner.2.1)
        (href (q.1.1 + TiltedIsing.unitVec q.1.2) hqInner.2.2)
    exact ⟨(congrArg (fun F : Set OrientedReferenceFace => q ∈ F) hinner).mp hqInner,
      hface.mp hqφ⟩
  · rintro ⟨hqInner, hqψ⟩
    have hqOld : q ∈ historyInnerFootprint X.history g :=
      (congrArg (fun F : Set OrientedReferenceFace => q ∈ F) hinner).mpr hqInner
    have hface : q ∈ orientedReferenceFaces φ.1 ↔
        q ∈ orientedReferenceFaces ψ.1 :=
      Interface.orientedReferenceFaces_mem_congr φ.1 ψ.1 q
        (href q.1.1 hqOld.2.1)
        (href (q.1.1 + TiltedIsing.unitVec q.1.2) hqOld.2.2)
    exact ⟨hqOld, hface.mpr hqψ⟩

/-- Every carried occurrence has the same lifted oriented-face slice after component transport.
The quotient slot and normal are retained, and the defect footprint and local reference columns
determine the face data (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedComponentOccurrenceFaces_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (i : SosStackCoverPieceIndex X.history X.component) :
    sosStackCoverOccurrenceFaces i =
      sosStackCoverOccurrenceFaces
        (sosMixedComponentOccurrenceIndexTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP i) := by
  cases i with
  | inl o =>
      let a' := sosPositiveLocality_outerHistoryDefectMap
        (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1
      have hface := sosPositiveLocality_outerFootprint_eq
        (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1
      change {q | q ∈ historyOuterFootprint X.history o.1.1 ∧
          q.1.2 = sosOuterPieceNormal o.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 0) = o.1.2.1} =
        {q | q ∈ historyOuterFootprint
              (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
                X P hfoot hψP) a' ∧
          q.1.2 = sosOuterPieceNormal o.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 0) = o.1.2.1}
      ext q
      simp only [Set.mem_setOf_eq]
      rw [hface]
  | inr o =>
      let g' := sosPositiveLocality_innerHistoryDefectMap
        (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1
      have hfaces := sosMixedInnerOccurrenceFaces_eq
        (hφ := hφ) (hψ := hψ) X P hfoot hφP hψP o.1.1 g' rfl
      change {q | q ∈ historyInnerFootprint X.history o.1.1 ∩
          orientedReferenceFaces φ.1 ∧
          q.1.2 = sosInnerPieceNormal o.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 1) = o.1.2.1} =
        {q | q ∈ historyInnerFootprint
              (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
                X P hfoot hψP) g' ∩ orientedReferenceFaces ψ.1 ∧
          q.1.2 = sosInnerPieceNormal o.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 1) = o.1.2.1}
      ext q
      simp only [Set.mem_setOf_eq]
      have hqeq := congrFun hfaces q
      constructor
      · rintro ⟨hq, hnormal, hslot⟩
        rw [hqeq] at hq
        exact ⟨hq, hnormal, hslot⟩
      · rintro ⟨hq, hnormal, hslot⟩
        rw [← hqeq] at hq
        exact ⟨hq, hnormal, hslot⟩

/-- Occurrence faces lie on the reference used to build their history. -/
theorem sosMixedComponentOccurrenceFaces_subset_reference
    {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ}
    {C : (historyOverlapGraph h).ConnectedComponent}
    (i : SosStackCoverPieceIndex h C) :
    sosStackCoverOccurrenceFaces i ⊆ orientedReferenceFaces φ.1 := by
  intro q hq
  cases i with
  | inl o =>
      have hqfoot : q ∈ historyOuterFootprint h o.1.1 := hq.1
      change q ∈ axisReferenceFootprint 0 φ.1 _ at hqfoot
      exact hqfoot.1
  | inr o =>
      change q ∈ historyInnerFootprint h o.1.1 ∩ orientedReferenceFaces φ.1 ∧ _ ∧ _ at hq
      exact hq.1.2

/-- Transport the finite nonempty stack-cover pieces along the connected-component history map.
Occurrence-tile equality transports the nonempty-slice condition. -/
noncomputable def sosMixedComponentActualPieceIndexTransport
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (i : SosStackCoverActualPieceIndex X.history X.component) :
    SosStackCoverActualPieceIndex
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP)
      ((sosPositiveLocality_historyOverlapGraphIso
        (hφ := hφ) (hψ := hψ) X P hfoot hψP).connectedComponentEquiv X.component) := by
  classical
  let Hnew := sosPositiveLocality_historyTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let Cnew := (sosPositiveLocality_historyOverlapGraphIso
    (hφ := hφ) (hψ := hψ) X P hfoot hψP).connectedComponentEquiv X.component
  cases i with
  | inl oi =>
      let o := oi.1
      let d' := sosPositiveLocality_outerHistoryDefectMap
        (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1
      have hmem : Sum.inl d' ∈ Cnew.supp := by
        have hm := sosPositiveLocality_historyDefectEquiv_mem_component
          (hφ := hφ) (hψ := hψ) X P hfoot hψP (Sum.inl o.1.1)
        change Sum.inl (sosPositiveLocality_outerHistoryDefectEquiv
          (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1) ∈ Cnew.supp at hm
        rw [sosPositiveLocality_outerHistoryDefectEquiv_apply] at hm
        exact hm
      have hslot : o.1.2.1 ∈ axisDefectStackCoverSlots d'.1 := by
        change o.1.2.1 ∈ axisDefectStackCoverSlots
          (sosPositiveLocality_outerDefectTransport
            (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1)
        rw [sosMixed_stackCoverSlots_eq_of_support_eq
          (sosPositiveLocality_outerDefectTransport_support
            (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1)]
        exact o.2.2
      let o' : SosStackCoverOuterOccurrence Hnew Cnew :=
        ⟨(d', o.1.2.1, o.1.2.2), ⟨hmem, hslot⟩⟩
      have hfaces := sosMixedComponentOccurrenceFaces_eq
        (hφ := hφ) (hψ := hψ) X P hfoot hφP hψP (Sum.inl o)
      have htiles := sosMixedOccurrencePeriodicTiles_eq_of_faces_eq
        (Sum.inl o) (Sum.inl o') hfaces
        (sosMixedComponentOccurrenceFaces_subset_reference (Sum.inl o))
        (sosMixedComponentOccurrenceFaces_subset_reference (Sum.inl o'))
      have hne : (sosStackCoverOccurrenceTiles (Sum.inl o')).Nonempty := by
        rcases oi.property with ⟨t, ht⟩
        have htmem : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t ∈
            (sosStackCoverOccurrenceTiles (Sum.inl o)).image
              (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) :=
          Finset.mem_image.mpr ⟨t, ht, rfl⟩
        have htmem' := (congrArg
          (fun T : Finset (PeriodicTile n Θ₁ Θ₂) =>
            sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t ∈ T) htiles).mp htmem
        obtain ⟨u, hu, _⟩ := Finset.mem_image.mp htmem'
        exact ⟨u, hu⟩
      exact Sum.inl ⟨o', hne⟩
  | inr gi =>
      let o := gi.1
      let g' := sosPositiveLocality_innerHistoryDefectMap
        (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1
      have hmem : Sum.inr g' ∈ Cnew.supp := by
        have hm := sosPositiveLocality_historyDefectEquiv_mem_component
          (hφ := hφ) (hψ := hψ) X P hfoot hψP (Sum.inr o.1.1)
        change Sum.inr (sosPositiveLocality_innerHistoryDefectEquiv
          (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1) ∈ Cnew.supp at hm
        rw [sosPositiveLocality_innerHistoryDefectEquiv_apply] at hm
        exact hm
      have hslot : o.1.2.1 ∈ axisDefectStackCoverSlots g'.1 := by
        change o.1.2.1 ∈ axisDefectStackCoverSlots
          (sosPositiveLocality_innerDefectTransport
            (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1
            (X.allDefectsInComponent (Sum.inr o.1.1)))
        rw [sosMixed_stackCoverSlots_eq_of_support_eq
          (sosPositiveLocality_innerDefectTransport_support
            (hφ := hφ) (hψ := hψ) X P hfoot hψP o.1.1
            (X.allDefectsInComponent (Sum.inr o.1.1)))]
        exact o.2.2
      let o' : SosStackCoverInnerOccurrence Hnew Cnew :=
        ⟨(g', o.1.2.1, o.1.2.2), ⟨hmem, hslot⟩⟩
      have hfaces := sosMixedComponentOccurrenceFaces_eq
        (hφ := hφ) (hψ := hψ) X P hfoot hφP hψP (Sum.inr o)
      have htiles := sosMixedOccurrencePeriodicTiles_eq_of_faces_eq
        (Sum.inr o) (Sum.inr o') hfaces
        (sosMixedComponentOccurrenceFaces_subset_reference (Sum.inr o))
        (sosMixedComponentOccurrenceFaces_subset_reference (Sum.inr o'))
      have hne : (sosStackCoverOccurrenceTiles (Sum.inr o')).Nonempty := by
        rcases gi.property with ⟨t, ht⟩
        have htmem : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t ∈
            (sosStackCoverOccurrenceTiles (Sum.inr o)).image
              (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) :=
          Finset.mem_image.mpr ⟨t, ht, rfl⟩
        have htmem' := (congrArg
          (fun T : Finset (PeriodicTile n Θ₁ Θ₂) =>
            sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t ∈ T) htiles).mp htmem
        obtain ⟨u, hu, _⟩ := Finset.mem_image.mp htmem'
        exact ⟨u, hu⟩
      exact Sum.inr ⟨o', hne⟩

/-- Forgetting the nonempty-slice witness commutes with transport of an actual piece. -/
theorem sosMixedComponentActualPieceCandidate_transport
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (i : SosStackCoverActualPieceIndex X.history X.component) :
    sosStackCoverActualPieceCandidate
        (sosMixedComponentActualPieceIndexTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hφP hψP i) =
      sosMixedComponentOccurrenceIndexTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP
        (sosStackCoverActualPieceCandidate i) := by
  cases i <;> rfl

/-- Equality of the projected tubes for every retained row gives equality of the periodic stack
enlargements. This keeps all period identifications in `projectPeriodicTile` and leaves the
uncovered quotient remainder unchanged (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixed_periodicStackEnlargement_eq_of_projectedTube_eq
    {n Θ₁ Θ₂ : ℕ+} {ι : Type*} [Fintype ι]
    {φ ψ : Set (HexVertex × HexVertex)}
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece)
    (L R : ℝ)
    (hTube : ∀ j : ↥(retainedRows pieces L),
      projectedTube n Θ₁ Θ₂ φ (retainedRow pieces L j) R =
        projectedTube n Θ₁ Θ₂ ψ (retainedRow pieces L j) R) :
    periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R =
      periodicStackEnlargement n Θ₁ Θ₂ ψ T pieces L R := by
  classical
  unfold periodicStackEnlargement
  apply congrArg (fun U : Set (PeriodicTile n Θ₁ Θ₂) =>
    U ∪ (periodicRowRemainder n Θ₁ Θ₂ T pieces L : Set _))
  ext q
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hq⟩
    exact ⟨j, (congrArg (fun U : Set (PeriodicTile n Θ₁ Θ₂) => q ∈ U)
      (hTube j)).mp hq⟩
  · rintro ⟨j, hq⟩
    exact ⟨j, (congrArg (fun U : Set (PeriodicTile n Θ₁ Θ₂) => q ∈ U)
      (hTube j)).mpr hq⟩

/-- The projected tube of a fixed straight row is determined by a common periodic tile pattern
that contains the source tube (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixed_projectedTube_eq_of_subset_commonPattern
    {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (J : StraightRow) (R : ℝ)
    (hTube : projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.1) J R ⊆ (P : Set _)) :
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage ψ.1) J R =
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.1) J R := by
  exact TiltedIsing.Impl.RG.projectedTube_eq_of_subset_commonPattern
    (physicalFootprintReference φ hφ) (physicalFootprintReference ψ hψ)
    P hPφ hPψ J R hTube

/-- Component transport preserves the quotient base footprint, selected piece range, and
allocated excess. The cross-reference row equality uses the actual occurrence chooser predicate
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedComponentTransport_localData
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    sosStackCoverComponentPeriodicTiles X.history X.component =
        sosStackCoverComponentPeriodicTiles
          (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
            X P hfoot hψP)
          ((sosPositiveLocality_historyOverlapGraphIso
            (hφ := hφ) (hψ := hψ) X P hfoot hψP).connectedComponentEquiv X.component) ∧
      Set.range (sosStackCoverComponentPeriodicPieces X.history X.component) =
        Set.range (sosStackCoverComponentPeriodicPieces
          (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
            X P hfoot hψP)
          ((sosPositiveLocality_historyOverlapGraphIso
            (hφ := hφ) (hψ := hψ) X P hfoot hψP).connectedComponentEquiv X.component)) ∧
      sosComponentTotalExcess X.history X.component =
        sosComponentTotalExcess
          (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
            X P hfoot hψP)
          ((sosPositiveLocality_historyOverlapGraphIso
            (hφ := hφ) (hψ := hψ) X P hfoot hψP).connectedComponentEquiv X.component) := by
  classical
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let Z := sosPositiveLocality_componentHistoryTransport
    (hφ := hψ) (hψ := hφ) Y P
      (sosPositiveLocality_componentHistoryTransport_footprint
        (hφ := hφ) (hψ := hψ) X P hfoot hψP) hφP
  have hYfoot : sosSingleComponentFootprint Y = P :=
    sosPositiveLocality_componentHistoryTransport_footprint
      (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hround : Z = X :=
    sosPositiveLocality_componentHistoryTransport_roundtrip
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP
  have hroundTiles :
      sosStackCoverComponentPeriodicTiles Z.history Z.component =
        sosStackCoverComponentPeriodicTiles X.history X.component :=
    congrArg (fun W : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ =>
      sosStackCoverComponentPeriodicTiles W.history W.component) hround
  have hroundPieces :
      Set.range (sosStackCoverComponentPeriodicPieces Z.history Z.component) =
        Set.range (sosStackCoverComponentPeriodicPieces X.history X.component) :=
    congrArg (fun W : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ =>
      Set.range (sosStackCoverComponentPeriodicPieces W.history W.component)) hround
  have htiles :
      sosStackCoverComponentPeriodicTiles X.history X.component =
        sosStackCoverComponentPeriodicTiles Y.history Y.component := by
    change (sosStackCoverComponentFaceTiles X.history X.component).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      (sosStackCoverComponentFaceTiles Y.history Y.component).image
        (sosStackCoverTileToPeriodicTile (φ := ψ) (hφ := hψ))
    rw [sosStackCover_componentPeriodicTiles_eq_actualOccurrenceImages,
      sosStackCover_componentPeriodicTiles_eq_actualOccurrenceImages]
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      let i := j
      let j' := sosMixedComponentActualPieceIndexTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hφP hψP j
      have hfaces := sosMixedComponentOccurrenceFaces_eq
        (hφ := hφ) (hψ := hψ) X P hfoot hφP hψP
        (sosStackCoverActualPieceCandidate i)
      have hcandidate := sosMixedComponentActualPieceCandidate_transport
        (hφ := hφ) (hψ := hψ) X P hfoot hφP hψP i
      have hfaces' : sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate i) =
          sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate j') := by
        exact hfaces.trans (congrArg sosStackCoverOccurrenceFaces hcandidate.symm)
      have htiles := sosMixedOccurrencePeriodicTiles_eq_of_faces_eq
        (sosStackCoverActualPieceCandidate i)
        (sosStackCoverActualPieceCandidate j') hfaces'
        (sosMixedComponentOccurrenceFaces_subset_reference
          (sosStackCoverActualPieceCandidate i))
        (sosMixedComponentOccurrenceFaces_subset_reference
          (sosStackCoverActualPieceCandidate j'))
      exact ⟨j', (congrArg (fun T : Finset (PeriodicTile n Θ₁ Θ₂) => t ∈ T)
        htiles).mp hj⟩
    · rintro ⟨i, hi⟩
      let j := sosMixedComponentActualPieceIndexTransport
        (hφ := hψ) (hψ := hφ) Y P hYfoot hψP hφP i
      have hfaces := sosMixedComponentOccurrenceFaces_eq
        (hφ := hψ) (hψ := hφ) Y P hYfoot hψP hφP
        (sosStackCoverActualPieceCandidate i)
      have hcandidate := sosMixedComponentActualPieceCandidate_transport
        (hφ := hψ) (hψ := hφ) Y P hYfoot hψP hφP i
      have hfaces' : sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate i) =
          sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate j) := by
        exact hfaces.trans (congrArg sosStackCoverOccurrenceFaces hcandidate.symm)
      have htiles := sosMixedOccurrencePeriodicTiles_eq_of_faces_eq
        (sosStackCoverActualPieceCandidate i)
        (sosStackCoverActualPieceCandidate j) hfaces'
        (sosMixedComponentOccurrenceFaces_subset_reference
          (sosStackCoverActualPieceCandidate i))
        (sosMixedComponentOccurrenceFaces_subset_reference
          (sosStackCoverActualPieceCandidate j))
      have hZunion : ∃ k : SosStackCoverActualPieceIndex Z.history Z.component,
          t ∈ (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate k)).image
            (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) := by
        exact ⟨j, (congrArg (fun T : Finset (PeriodicTile n Θ₁ Θ₂) => t ∈ T)
          htiles).mp hi⟩
      have hZtiles : t ∈ sosStackCoverComponentPeriodicTiles Z.history Z.component := by
        change t ∈ (sosStackCoverComponentFaceTiles Z.history Z.component).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))
        rw [sosStackCover_componentPeriodicTiles_eq_actualOccurrenceImages]
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact hZunion
      have hXtiles : t ∈ sosStackCoverComponentPeriodicTiles X.history X.component :=
        (congrArg (fun T : Finset (PeriodicTile n Θ₁ Θ₂) => t ∈ T)
          hroundTiles).mp hZtiles
      change t ∈ (sosStackCoverComponentFaceTiles X.history X.component).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) at hXtiles
      rw [sosStackCover_componentPeriodicTiles_eq_actualOccurrenceImages] at hXtiles
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hXtiles
      exact hXtiles
  have hpieces :
      Set.range (sosStackCoverComponentPeriodicPieces X.history X.component) =
        Set.range (sosStackCoverComponentPeriodicPieces Y.history Y.component) := by
    ext J
    constructor
    · rintro ⟨i, hi⟩
      let j := sosMixedComponentActualPieceIndexTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hφP hψP i
      have hfaces := sosMixedComponentOccurrenceFaces_eq
        (hφ := hφ) (hψ := hψ) X P hfoot hφP hψP
        (sosStackCoverActualPieceCandidate i)
      have hcandidate := sosMixedComponentActualPieceCandidate_transport
        (hφ := hφ) (hψ := hψ) X P hfoot hφP hψP i
      have hfaces' : sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate i) =
          sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate j) := by
        exact hfaces.trans (congrArg sosStackCoverOccurrenceFaces hcandidate.symm)
      have hrow := sosMixedStackCoverActualPieceRow_eq_of_faces_eq
        X.history Y.history X.component Y.component i j hfaces'
        (sosMixedComponentOccurrenceFaces_subset_reference
          (sosStackCoverActualPieceCandidate i))
        (sosMixedComponentOccurrenceFaces_subset_reference
          (sosStackCoverActualPieceCandidate j))
      exact ⟨j, hrow.symm.trans hi⟩
    · rintro ⟨j, hj⟩
      let i := sosMixedComponentActualPieceIndexTransport
        (hφ := hψ) (hψ := hφ) Y P hYfoot hψP hφP j
      have hfaces := sosMixedComponentOccurrenceFaces_eq
        (hφ := hψ) (hψ := hφ) Y P hYfoot hψP hφP
        (sosStackCoverActualPieceCandidate j)
      have hcandidate := sosMixedComponentActualPieceCandidate_transport
        (hφ := hψ) (hψ := hφ) Y P hYfoot hψP hφP j
      have hfaces' : sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate j) =
          sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate i) := by
        exact hfaces.trans (congrArg sosStackCoverOccurrenceFaces hcandidate.symm)
      have hrow := sosMixedStackCoverActualPieceRow_eq_of_faces_eq
        Y.history Z.history Y.component Z.component j i hfaces'
        (sosMixedComponentOccurrenceFaces_subset_reference
          (sosStackCoverActualPieceCandidate j))
        (sosMixedComponentOccurrenceFaces_subset_reference
          (sosStackCoverActualPieceCandidate i))
      have hZrange : J ∈ Set.range
          (sosStackCoverComponentPeriodicPieces Z.history Z.component) :=
        ⟨i, hrow.symm.trans hj⟩
      exact (congrArg (fun S : Set StackCoverPiece => J ∈ S) hroundPieces).mp hZrange
  have hexcess : sosComponentTotalExcess X.history X.component =
      sosComponentTotalExcess Y.history Y.component := by
    calc
      _ = X.history.excess :=
        (sosSingleComponentHistory_excess_eq_component X).symm
      _ = Y.history.excess :=
        (sosPositiveLocality_componentHistoryTransport_excess
          (hφ := hφ) (hψ := hψ) X P hfoot hψP).symm
      _ = _ := sosSingleComponentHistory_excess_eq_component Y
  exact ⟨htiles, hpieces, hexcess⟩

/-- A transported component has the same enlarged pattern when both deterministic patterns lie
in the common connected quotient pattern. In the low-excess case, each retained tube lies in
that pattern, so the common-pattern closure lemma identifies the tubes row by row
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedComponentPattern_eq_of_localData
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (A : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = A)
    (hφA : A ⊆ orientedReferenceFaces φ.1)
    (hψA : A ⊆ orientedReferenceFaces ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (hQφ : sosEnlargedComponentPattern S X.history X.component ⊆ P) :
    sosEnlargedComponentPattern S X.history X.component =
      sosEnlargedComponentPattern S
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          X A hfoot hψA)
        ((sosPositiveLocality_historyOverlapGraphIso
          (hφ := hφ) (hψ := hψ) X A hfoot hψA).connectedComponentEquiv X.component) := by
  classical
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X A hfoot hψA
  change sosEnlargedComponentPattern S X.history X.component =
    sosEnlargedComponentPattern S Y.history Y.component
  have hdata := sosMixedComponentTransport_localData
    (hφ := hφ) (hψ := hψ) X A hfoot hφA hψA
  have hTiles : sosStackCoverComponentPeriodicTiles X.history X.component =
      sosStackCoverComponentPeriodicTiles Y.history Y.component := by
    simpa [Y, sosPositiveLocality_componentHistoryTransport] using hdata.1
  have hPieces : Set.range (sosStackCoverComponentPeriodicPieces X.history X.component) =
      Set.range (sosStackCoverComponentPeriodicPieces Y.history Y.component) := by
    simpa [Y, sosPositiveLocality_componentHistoryTransport] using hdata.2.1
  have hExcess : sosComponentTotalExcess X.history X.component =
      sosComponentTotalExcess Y.history Y.component := by
    simpa [Y, sosPositiveLocality_componentHistoryTransport] using hdata.2.2
  by_cases hlarge : ((sosStackCoverComponentPeriodicTiles X.history X.component).card : ℝ) /
      Real.sqrt β ≤ sosComponentTotalExcess X.history X.component
  · have hlargeY : ((sosStackCoverComponentPeriodicTiles Y.history Y.component).card : ℝ) /
        Real.sqrt β ≤ sosComponentTotalExcess Y.history Y.component := by
      simpa [hTiles, hExcess] using hlarge
    unfold sosEnlargedComponentPattern
    rw [dif_pos hlarge, dif_pos hlargeY, hTiles]
  · have hlow : sosComponentTotalExcess X.history X.component <
        ((sosStackCoverComponentPeriodicTiles X.history X.component).card : ℝ) /
          Real.sqrt β := lt_of_not_ge hlarge
    have hlowY : sosComponentTotalExcess Y.history Y.component <
        ((sosStackCoverComponentPeriodicTiles Y.history Y.component).card : ℝ) /
          Real.sqrt β := by
      simpa [hTiles, hExcess] using hlow
    have hQleft := sosEnlargedComponentPattern_eq_periodicStackEnlargement_of_lowExcess
      S X.history X.component hlow
    have hQright := sosEnlargedComponentPattern_eq_periodicStackEnlargement_of_lowExcess
      S Y.history Y.component hlowY
    have hQφ' : (sosEnlargedComponentPattern S X.history X.component :
        Set (PeriodicTile n Θ₁ Θ₂)) ⊆ (P : Set _) := by
      intro q hq
      exact hQφ hq
    have hTube : ∀ j : ↥(retainedRows
        (sosStackCoverComponentPeriodicPieces X.history X.component) (historyLength β)),
        projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.1)
          (retainedRow (sosStackCoverComponentPeriodicPieces X.history X.component)
            (historyLength β) j) (historyRadius β) ⊆ (P : Set _) := by
      intro j q hq
      apply hQφ'
      rw [hQleft]
      change q ∈
        (⋃ k : ↥(retainedRows
          (sosStackCoverComponentPeriodicPieces X.history X.component) (historyLength β)),
          projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.1)
            (retainedRow (sosStackCoverComponentPeriodicPieces X.history X.component)
              (historyLength β) k) (historyRadius β)) ∪ _
      exact Or.inl (Set.mem_iUnion.mpr ⟨j, hq⟩)
    have hTubes : ∀ j : ↥(retainedRows
        (sosStackCoverComponentPeriodicPieces X.history X.component) (historyLength β)),
        projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage ψ.1)
          (retainedRow (sosStackCoverComponentPeriodicPieces X.history X.component)
            (historyLength β) j) (historyRadius β) =
        projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.1)
          (retainedRow (sosStackCoverComponentPeriodicPieces X.history X.component)
            (historyLength β) j) (historyRadius β) := by
      intro j
      exact sosMixed_projectedTube_eq_of_subset_commonPattern φ ψ hφ hψ P hPφ hPψ
        (retainedRow (sosStackCoverComponentPeriodicPieces X.history X.component)
          (historyLength β) j) (historyRadius β) (hTube j)
    have hstack := sosMixed_periodicStackEnlargement_eq_of_projectedTube_eq
      (sosStackCoverComponentPeriodicTiles X.history X.component)
      (sosStackCoverComponentPeriodicPieces X.history X.component)
      (historyLength β) (historyRadius β) hTubes
    have hpiecesReindex := periodicStackEnlargement_eq_of_pieceRange_eq
      (surfacePlaquetteImage ψ.1)
      (sosStackCoverComponentPeriodicTiles X.history X.component)
      (sosStackCoverComponentPeriodicPieces X.history X.component)
      (sosStackCoverComponentPeriodicPieces Y.history Y.component)
      hPieces (historyLength β) (historyRadius β)
    apply Finset.coe_injective
    calc
      (sosEnlargedComponentPattern S X.history X.component : Set _) =
          periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.1)
            (sosStackCoverComponentPeriodicTiles X.history X.component)
            (sosStackCoverComponentPeriodicPieces X.history X.component)
            (historyLength β) (historyRadius β) := hQleft
      _ = periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage ψ.1)
            (sosStackCoverComponentPeriodicTiles X.history X.component)
            (sosStackCoverComponentPeriodicPieces X.history X.component)
            (historyLength β) (historyRadius β) := hstack.symm
      _ = periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage ψ.1)
            (sosStackCoverComponentPeriodicTiles Y.history Y.component)
            (sosStackCoverComponentPeriodicPieces Y.history Y.component)
            (historyLength β) (historyRadius β) := by
              calc
                _ = periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage ψ.1)
                      (sosStackCoverComponentPeriodicTiles X.history X.component)
                      (sosStackCoverComponentPeriodicPieces Y.history Y.component)
                      (historyLength β) (historyRadius β) := hpiecesReindex
                _ = _ := by rw [hTiles]
      _ = (sosEnlargedComponentPattern S Y.history Y.component : Set _) := hQright.symm

/-- A connected quotient pattern occurring in both periodic references determines their
canonical lifted face data up to one common diagonal translation.  The intrinsic-lift argument
also fixes the displacement around every quotient cycle, so the same `K` works across
noncontractible paths and retains their prescribed period offsets (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedEnvelopes_sharedLift
    {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ K : ℤ, ∀ t ∈ P,
      ((physicalFootprintReference φ hφ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        ((physicalFootprintReference ψ hψ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
            (K, K, K) := by
  exact TiltedIsing.Impl.RG.periodicReference_faceAt_intrinsicTranslation
    (physicalFootprintReference φ hφ) (physicalFootprintReference ψ hψ)
    P hPφ hPψ hconn

/-- Translation of a physical plaquette bond by the diagonal lift displacement. -/
def sosMixedTranslateBond (K : ℤ) (b : Bond) : Bond := (b.1 + (K, K, K), b.2)

/-- The shared-lift statement identifies the actual lifted bonds after applying the common
diagonal translation; it preserves the bond direction. -/
theorem sosMixedEnvelopes_sharedLift_bond
    {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ K : ℤ, ∀ t ∈ P,
      ((physicalFootprintReference ψ hψ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val =
        sosMixedTranslateBond K
          ((physicalFootprintReference φ hφ).faceAt
            (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val := by
  obtain ⟨K, hK⟩ := sosMixedEnvelopes_sharedLift φ ψ hφ hψ P hPφ hPψ hconn
  refine ⟨K, ?_⟩
  intro t ht
  have h := hK t ht
  apply Prod.ext
  · exact h.2
  · exact h.1.symm

/-- The cube translation representing a lift shift by `K`. -/
def sosMixedLiftTranslation (K : ℤ) : Cube := (K, K, K)

/-- Translate a spin configuration forward by `K` in the diagonal lift direction. Thus the
translated configuration is `σ(c - (K,K,K))`, and features move by `+(K,K,K)`. -/
def sosMixedLiftTranslateConfiguration (K : ℤ) (σ : Cube → Bool) : Cube → Bool :=
  TiltedIsing.Impl.Erasure.translateConfiguration (-sosMixedLiftTranslation K) σ

/-- Pointwise form of the forward-translation convention. -/
theorem sosMixedLiftTranslateConfiguration_apply (K : ℤ) (σ : Cube → Bool) (c : Cube) :
    sosMixedLiftTranslateConfiguration K σ c = σ (c - sosMixedLiftTranslation K) := by
  simp [sosMixedLiftTranslateConfiguration,
    TiltedIsing.Impl.Erasure.translateConfiguration, sosMixedLiftTranslation,
    Prod.add_def, sub_eq_add_neg]

/-- The inverse-shift law for configurations. All defect and history round trips use this
forward-shift convention. -/
theorem sosMixedLiftTranslateConfiguration_inverse (K : ℤ) (σ : Cube → Bool) :
    sosMixedLiftTranslateConfiguration (-K) (sosMixedLiftTranslateConfiguration K σ) = σ := by
  funext c
  rw [sosMixedLiftTranslateConfiguration_apply, sosMixedLiftTranslateConfiguration_apply]
  congr 1
  ext <;> simp [sosMixedLiftTranslation, Prod.sub_def, sub_eq_add_neg] <;> ring

/-- The tilted cutoff height changes by a constant under a diagonal lift translation. -/
theorem sosMixedLiftTranslateHeight (n Θ₁ Θ₂ : ℕ+) (K : ℤ) (c : Cube) :
    interfaceTiltedHeight n Θ₁ Θ₂ (c + sosMixedLiftTranslation K) =
      interfaceTiltedHeight n Θ₁ Θ₂ c +
        (K : ℝ) *
          (1 + ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
            ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)) := by
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  unfold interfaceTiltedHeight sosMixedLiftTranslation
  simp only [Prod.add_def]
  push_cast
  field_simp [hn]
  ring_nf

/-- Translating a finite-slab periodic configuration along the lift axis only enlarges its slab
cutoff by the ceiling of the absolute height shift. -/
theorem sosMixedLiftTranslate_mem_tiltedConfigs
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (K : ℤ) :
    sosMixedLiftTranslateConfiguration K σ.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂
      (M + ⌈|((K : ℝ) *
        (1 + ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
          ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)))|⌉₊) := by
  let δ : ℝ := (K : ℝ) *
    (1 + ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ))
  let N : ℕ := M + ⌈|δ|⌉₊
  have hceil : |δ| ≤ (⌈|δ|⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil |δ|
  have hδlower : - (⌈|δ|⌉₊ : ℝ) ≤ δ := by
    have := neg_abs_le δ
    linarith
  have hδupper : δ ≤ (⌈|δ|⌉₊ : ℝ) := by
    have := le_abs_self δ
    linarith
  have htrue (c : Cube) (hc : σ.1 c = true) :
      interfaceTiltedHeight n Θ₁ Θ₂ c ≤ (M : ℝ) := by
    by_contra hh
    have htop := σ.2.2.2 c
      ((inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ M c).mpr (lt_of_not_ge hh))
    simp [hc] at htop
  have hfalse (c : Cube) (hc : σ.1 c = false) :
      -(M : ℝ) ≤ interfaceTiltedHeight n Θ₁ Θ₂ c := by
    by_contra hh
    have hbottom := σ.2.2.1 c
      ((inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ M c).mpr (lt_of_not_ge hh))
    simp [hc] at hbottom
  change sosMixedLiftTranslateConfiguration K σ.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N
  refine ⟨?_, ?_⟩
  · intro c
    have hp := σ.2.1 (c - sosMixedLiftTranslation K)
    let p₁ : Cube := (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ))
    let p₂ : Cube := (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ))
    constructor
    · change σ.1 ((c.1 + ((n : ℕ) : ℤ), c.2.1,
        c.2.2 - ((Θ₁ : ℕ) : ℤ)) -
        sosMixedLiftTranslation K) = σ.1 (c - sosMixedLiftTranslation K)
      have hcoord : (c.1 + ((n : ℕ) : ℤ), c.2.1,
          c.2.2 - ((Θ₁ : ℕ) : ℤ)) -
          sosMixedLiftTranslation K =
          (c - sosMixedLiftTranslation K) + p₁ := by
        ext <;> simp [sosMixedLiftTranslation, p₁, Prod.add_def, sub_eq_add_neg] <;> ring
      rw [hcoord]
      simpa [p₁, Prod.add_def, sub_eq_add_neg] using hp.1
    · change σ.1 ((c.1, c.2.1 + ((n : ℕ) : ℤ),
        c.2.2 - ((Θ₂ : ℕ) : ℤ)) -
        sosMixedLiftTranslation K) = σ.1 (c - sosMixedLiftTranslation K)
      have hcoord : (c.1, c.2.1 + ((n : ℕ) : ℤ),
          c.2.2 - ((Θ₂ : ℕ) : ℤ)) -
          sosMixedLiftTranslation K =
          (c - sosMixedLiftTranslation K) + p₂ := by
        ext <;> simp [sosMixedLiftTranslation, p₂, Prod.add_def, sub_eq_add_neg] <;> ring
      rw [hcoord]
      simpa [p₂, Prod.add_def, sub_eq_add_neg] using hp.2
  · refine ⟨?_, ?_⟩
    · intro c hbottom
      have hlevel := (inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N c).mp hbottom
      by_contra hc
      have hc' : σ.1 (c - sosMixedLiftTranslation K) = false := by
        apply Bool.eq_false_of_not_eq_true
        simpa [sosMixedLiftTranslateConfiguration_apply] using hc
      have hb := hfalse (c - sosMixedLiftTranslation K) hc'
      have hshift : interfaceTiltedHeight n Θ₁ Θ₂
          (c - sosMixedLiftTranslation K) = interfaceTiltedHeight n Θ₁ Θ₂ c - δ := by
        have h := sosMixedLiftTranslateHeight n Θ₁ Θ₂ K (c - sosMixedLiftTranslation K)
        have h' : interfaceTiltedHeight n Θ₁ Θ₂ c =
            interfaceTiltedHeight n Θ₁ Θ₂ (c - sosMixedLiftTranslation K) + δ := by
          simpa [δ, sosMixedLiftTranslation, Prod.add_def, Prod.sub_def, sub_eq_add_neg,
            add_assoc] using h
        linarith
      rw [hshift] at hb
      dsimp [N] at hlevel
      push_cast at hlevel
      linarith [hδlower]
    · intro c htop
      have hlevel := (inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N c).mp htop
      by_contra hc
      have hc' : σ.1 (c - sosMixedLiftTranslation K) = true := by
        apply Bool.eq_true_of_not_eq_false
        simpa [sosMixedLiftTranslateConfiguration_apply] using hc
      have hb := htrue (c - sosMixedLiftTranslation K) hc'
      have hshift : interfaceTiltedHeight n Θ₁ Θ₂
          (c - sosMixedLiftTranslation K) = interfaceTiltedHeight n Θ₁ Θ₂ c - δ := by
        have h := sosMixedLiftTranslateHeight n Θ₁ Θ₂ K (c - sosMixedLiftTranslation K)
        have h' : interfaceTiltedHeight n Θ₁ Θ₂ c =
            interfaceTiltedHeight n Θ₁ Θ₂ (c - sosMixedLiftTranslation K) + δ := by
          simpa [δ, sosMixedLiftTranslation, Prod.add_def, Prod.sub_def, sub_eq_add_neg,
            add_assoc] using h
        linarith
      rw [hshift] at hb
      dsimp [N] at hlevel
      push_cast at hlevel
      linarith [hδupper]

/-- The translated periodic reference remains a surface in the same tilted sector. -/
noncomputable def sosMixedLiftTranslateReference
    {n Θ₁ Θ₂ : ℕ+} (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) :
    PeriodicTorusSurface n Θ₁ Θ₂ := by
  let M := Classical.choose φ.property
  have hM := Classical.choose_spec φ.property
  let htranslated := sosMixedLiftTranslate_mem_tiltedConfigs n Θ₁ Θ₂ M ⟨φ.1, hM⟩ K
  exact ⟨sosMixedLiftTranslateConfiguration K φ.1,
    ⟨M + ⌈|((K : ℝ) *
      (1 + ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
        ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)))|⌉₊, htranslated⟩⟩

/-- Coordinatewise monotonicity is invariant under translating the configuration. -/
theorem sosMixedLiftTranslate_antitone {i : Fin 3} (K : ℤ) {σ : Cube → Bool}
    (hσ : AntitoneIn i σ) :
    AntitoneIn i (sosMixedLiftTranslateConfiguration K σ) := by
  intro c
  let γ := sosMixedLiftTranslation K
  have hcoord : stepCube c i - γ = stepCube (c - γ) i := by
    fin_cases i <;> ext <;>
      simp [stepCube, setCubeCoord, cubeCoord, γ, sosMixedLiftTranslation,
        Prod.add_def, Prod.sub_def, sub_eq_add_neg] <;> omega
  change σ (stepCube c i - γ) ≤ σ (c - γ)
  rw [hcoord]
  exact hσ (c - γ)

/-- Diagonal lift translation preserves the monotone-reference predicate. -/
theorem sosMixedLiftTranslate_monotone {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    IsMonotoneSurface (sosMixedLiftTranslateReference K φ).1 := by
  exact ⟨sosMixedLiftTranslate_antitone K hφ.1,
    sosMixedLiftTranslate_antitone K hφ.2.1,
    sosMixedLiftTranslate_antitone K hφ.2.2⟩

/-!
## `sosMixedEnvelopes_sharedLift`

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopes_sharedLift
    {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ K : ℤ, ∀ t ∈ P,
      ((physicalFootprintReference φ hφ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        ((physicalFootprintReference ψ hψ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
            (K, K, K)
```

* Both projected containment hypotheses appear as `hPφ` and `hPψ`; each tile of `P` occurs in
  both reference tilings.
* The connected quotient hypothesis is `hconn`; the intrinsic-lift theorem propagates one
  translation along every path and enforces its displacement around quotient cycles.
* The conclusion supplies a single integer `K` for every tile in `P`, with face orientations
  equal and face lifts differing by `(K,K,K)`. The fixed quotient retains all source periods.
* Source: the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`], using the monodromy argument at §4.1.1 [`sec:canonical-extension`].
* This bridge is proved; it does not by itself prove enlarged-coefficient translation
  invariance or discharge `SosEnlargedCoefficientLocality`.

## `sosMixedEnvelopes_sharedLift_bond`

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopes_sharedLift_bond
    {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ K : ℤ, ∀ t ∈ P,
      ((physicalFootprintReference ψ hψ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val =
        sosMixedTranslateBond K
          ((physicalFootprintReference φ hφ).faceAt
            (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val
```

* Hypotheses `hPφ`, `hPψ`, and `hconn` are the same quotient-pattern containment and
  connectedness clauses as in the preceding bridge.
* The conclusion packages each physical lift's basepoint and direction into one `Bond` equality
  after the common `(K,K,K)` translation. The preceding theorem also records the matching
  direction separately; occupied-side orientation remains fixed by the tile label.
* This is the lifted oriented-face form of the monodromy bridge; it preserves the quotient
  periods and introduces no further source hypothesis.

## Diagonal translation of monotone references

Lean statements, verbatim:

```lean
theorem sosMixedLiftTranslate_antitone {i : Fin 3} (K : ℤ) {σ : Cube → Bool}
    (hσ : AntitoneIn i σ) :
    AntitoneIn i (sosMixedLiftTranslateConfiguration K σ)

theorem sosMixedLiftTranslate_monotone {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    IsMonotoneSurface (sosMixedLiftTranslateReference K φ).1
```

* Coordinatewise antitonicity is preserved by the coordinate shift in the definition of
  `translateConfiguration`.
* `sosMixedLiftTranslate_monotone` combines the three coordinatewise facts and applies them to
  the periodic reference whose existence-in-slab witness was established above.
* These declarations establish the translated reference carrier predicate; they do not assert
  coefficient invariance.

## Periodic reference under diagonal translation

Lean declarations, verbatim:

```lean
theorem sosMixedLiftTranslateHeight (n Θ₁ Θ₂ : ℕ+) (K : ℤ) (c : Cube) :
    interfaceTiltedHeight n Θ₁ Θ₂ (c + sosMixedLiftTranslation K) =
      interfaceTiltedHeight n Θ₁ Θ₂ c +
        (K : ℝ) *
          (1 + ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
            ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ))

theorem sosMixedLiftTranslate_mem_tiltedConfigs
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (K : ℤ) :
    ∃ M' : ℕ,
      sosMixedLiftTranslateConfiguration K σ.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M'

noncomputable def sosMixedLiftTranslateReference
    {n Θ₁ Θ₂ : ℕ+} (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) :
    PeriodicTorusSurface n Θ₁ Θ₂
```

* The first declaration computes the exact height offset of the diagonal lift translation.
* The second enlarges the existential slab cutoff by the ceiling of the absolute offset, preserving
  both tilted periods and both constant exterior phases.
* The third uses that witness to construct a reference in the same periodic-sector carrier.
* The axioms for these declarations are printed above; only the standard quotient/classical
  axioms occur.
-/

end
end TiltedIsing.Impl.Sos
end

