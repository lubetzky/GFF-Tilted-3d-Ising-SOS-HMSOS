-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleCommonFaces
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalAtomMatch
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasDiagonalHistory
import TiltedIsing.Impl.Interface.InterfaceMarkedGasDiagonalEnergy
import TiltedIsing.Impl.Interface.InterfaceMarkedGasReferenceVerticalCover
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionLiftRegrouping

/-! # Diagonal alignment of decoded RG reference faces -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical

noncomputable section

/-- Decoding a tile pattern is precisely the quotient image of its physical face window. -/
theorem interfaceRgPatternFaces_coe_eq_window_image
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (↑(interfaceRgPatternFaces M P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        sosSmallLocality_faceWindow (interfaceReferenceSurface M) P := by
  ext f
  constructor
  · intro hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
    obtain ⟨q, hq, horbit⟩ := t.property
    refine ⟨q, ⟨hq, ?_⟩, horbit⟩
    rw [← sosSmallLocality_tileMap_eq_face t q hq horbit.symm
      (hφ := sosPhysicalImageReference_monotone M)]
    exact (Finset.mem_filter.mp ht).2
  · rintro ⟨q, ⟨hq, htile⟩, rfl⟩
    let t : SosStackCoverTile n Θ₁ Θ₂ (interfaceReferenceSurface M) :=
      ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q, ⟨q, hq, rfl⟩⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, ?_, rfl⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [sosSmallLocality_tileMap_eq_face t q hq rfl
      (hφ := sosPhysicalImageReference_monotone M)]
    exact htile

/-- An alignment of the physical window induces the same shift on its decoded quotient faces. -/
theorem interfaceRgActualReference_decodedFaces_of_alignment
    {n Θ₁ Θ₂ : ℕ+} (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (K : ℤ)
    (hK : sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) P) :
    (↑(interfaceRgPatternFaces N P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) =
      (fun f : InterfaceFaceOf n Θ₁ Θ₂ =>
        ((f.1.1 + QuotientAddGroup.mk (K,K,K), f.1.2), f.2)) ''
        (↑(interfaceRgPatternFaces M P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) := by
  rw [interfaceRgPatternFaces_coe_eq_window_image, interfaceRgPatternFaces_coe_eq_window_image,
    ← hK, Set.image_image, Set.image_image]
  apply congrArg (fun f : OrientedReferenceFace → InterfaceFaceOf n Θ₁ Θ₂ =>
    f '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P)
  funext q
  change (((QuotientAddGroup.mk (q.1.1 + (K,K,K)) :
    PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)), q.1.2), q.2) =
      ((QuotientAddGroup.mk q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)
  rw [QuotientAddGroup.mk_add]

/-- A common connected RG pattern has a single diagonal translation
relating all decoded quotient reference faces. -/
theorem interfaceRgActualReference_decodedFaces_diagonal
    {n Θ₁ Θ₂ : ℕ+} (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hM : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend)
    (hN : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface N)
        (sosPhysicalImageReference_monotone N)).matching.descend) :
    ∃ K : ℤ, (↑(interfaceRgPatternFaces N P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) =
      (fun f : InterfaceFaceOf n Θ₁ Θ₂ =>
        ((f.1.1 + QuotientAddGroup.mk (K,K,K), f.1.2), f.2)) ''
        (↑(interfaceRgPatternFaces M P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) := by
  obtain ⟨K, hK⟩ := interfaceRgActualReference_faceWindow_alignment M N P hM hN
  exact ⟨K, interfaceRgActualReference_decodedFaces_of_alignment M N P K hK⟩

/-- The inverse alignment is given by the negative diagonal shift. -/
theorem interfaceRgActualReference_faceWindow_alignment_symm
    {n Θ₁ Θ₂ : ℕ+} (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (K : ℤ)
    (hK : sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) P) :
    sosLocalityFaceShift (-K,-K,-K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface N) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface M) P := by
  have hshift (q : OrientedReferenceFace) :
      sosLocalityFaceShift (-K,-K,-K) (sosLocalityFaceShift (K,K,K) q) = q := by
    change ((q.1.1 + (K,K,K) + -(K,K,K), q.1.2), q.2) = q
    rw [add_assoc, add_neg_cancel, add_zero]
  rw [← hK, Set.image_image]
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa only [Function.comp_apply, hshift] using hr
  · intro hq
    exact ⟨q, hq, hshift q⟩

private theorem lowerStages_eq_of_noColumnComponent
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (H : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square) (k : ℤ)
    (hno : ¬ ∃ C, columnReferenceFace φ.1 z ∈ historyFootprint H C) :
    H.intermediate (z.1, z.2, k) = φ.1 (z.1, z.2, k) ∧
      H.finalSurface (z.1, z.2, k) = φ.1 (z.1, z.2, k) := by
  have hi : H.intermediate (z.1, z.2, k) = φ.1 (z.1, z.2, k) := by
    by_contra h
    obtain ⟨C, hC, _⟩ := sosColumnComponent H z (Or.inl ⟨k, h⟩)
    exact hno ⟨C, hC.1⟩
  have hf : H.finalSurface (z.1, z.2, k) = H.intermediate (z.1, z.2, k) := by
    by_contra h
    obtain ⟨C, hC, _⟩ := sosColumnComponent H z (Or.inr ⟨k, h⟩)
    exact hno ⟨C, hC.1⟩
  exact ⟨hi, hf.trans hi⟩

private theorem transportedLowerStages_disagree_iff
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace) (ha : interfaceProposedGroupFootprint a ⊆ P)
    (hP : P ⊆ orientedReferenceFaces ψ.1) (z : Square) (k : ℤ) :
    let H := interfaceComponentsTransportLowerHistory a hψ P ha hP
    (H.intermediate (z.1, z.2, k) ≠ ψ.1 (z.1, z.2, k) ↔
      a.history.lower.intermediate (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)) ∧
    (H.finalSurface (z.1, z.2, k) ≠ ψ.1 (z.1, z.2, k) ↔
      a.history.lower.finalSurface (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)) := by
  intro H
  by_cases h : ∃ C, columnReferenceFace φ.1 z ∈ historyFootprint a.history.lower C
  · obtain ⟨C, hC⟩ := h
    have hmem := interfaceComponentsTransportLowerComponent_mem a C
    have href := interfaceComponents_referenceColumn_eq hφ hψ P hP z
      (ha (interfaceProposedGroup_lowerFootprint_subset a C hC)) k
    have hi := interfaceMarkedGas_lowerHistoryTransport_intermediate_column a hψ P ha hP C hmem z hC k
    have hf := interfaceComponentsLowerHistoryTransport_final_column a hψ P ha hP C hmem z hC k
    change (_ ≠ _ ↔ _ ≠ _) ∧ (_ ≠ _ ↔ _ ≠ _)
    rw [show H.intermediate (z.1, z.2, k) = _ from hi,
      show H.finalSurface (z.1, z.2, k) = _ from hf, href]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have ht : ¬ ∃ C, columnReferenceFace ψ.1 z ∈ historyFootprint H C := by
      rintro ⟨D, hD⟩
      let e := interfaceComponentsTransportLowerComponentEquiv a hψ P ha hP
      obtain ⟨C, rfl⟩ := e.surjective D
      change columnReferenceFace ψ.1 z ∈ historyFootprint
        (interfaceComponentsTransportLowerHistory a hψ P ha hP)
        (interfaceComponentsTransportLowerComponentEquiv a hψ P ha hP C) at hD
      rw [interfaceComponentsTransportLowerComponentEquiv_footprint] at hD
      obtain ⟨m, hm⟩ := φ.2
      have hgraph := graphConfiguration_of_verticalAntitone φ.1
        (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ m φ.1 hm 2) hφ.2.2
      have hheight := (columnReferenceFace_mem_iff ψ.1 φ.1 hgraph z).mp
        (historyFootprint_subset _ _ hD)
      have hface : columnReferenceFace ψ.1 z = columnReferenceFace φ.1 z := by
        simp [columnReferenceFace, hheight]
      exact h ⟨C, hface ▸ hD⟩
    obtain ⟨hi, hf⟩ := lowerStages_eq_of_noColumnComponent a.history.lower z k h
    obtain ⟨hi', hf'⟩ := lowerStages_eq_of_noColumnComponent H z k ht
    simp [hi, hf, hi', hf']

private theorem transportedInterface_disagree_iff
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace) (ha : interfaceProposedGroupFootprint a ⊆ P)
    (hP : P ⊆ orientedReferenceFaces ψ.1) (c : Cube) :
    let b := interfaceComponentsTransportGroup a hψ P ha hP
    b.history.interface c ≠ ψ.1 c ↔ a.history.interface c ≠ φ.1 c := by
  intro b
  by_cases hs : ∃ d ∈ a.history.verticalDefects, axisPlanePoint 2 c ∈ axisSupportLift 2 d.support
  · obtain ⟨d, hd, hc⟩ := hs
    let e : ↥a.history.verticalDefects := ⟨d, hd⟩
    let f := interfaceComponentsTransportVerticalDefect a hψ P ha hP e
    have hf : f ∈ b.history.verticalDefects := by
      change f ∈ interfaceComponentsTransportVerticalFamily a hψ P ha hP
      exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
    have hfc : axisPlanePoint 2 c ∈ axisSupportLift 2 f.support := by simpa [f] using hc
    have hnew : b.history.interface c = f.configuration c := by
      rw [b.history.interfaceIsPatch]
      exact combineAxisDefectFamily_eq_on_support _ _ f hf c hfc
    have hold : a.history.interface c = d.configuration c := by
      rw [a.history.interfaceIsPatch]
      exact combineAxisDefectFamily_eq_on_support _ _ d hd c hc
    have hcfg : f.configuration c = d.configuration c := by
      change rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 a.history.lower.finalSurface))
        (sosPositiveLocality_singletonSeparated d) _ c = d.configuration c
      exact rebaseAxisDefectPatch_eq_on_support _ _ _ d (by simp) c hc
    let z := axisPlanePoint 2 c
    have hz : z ∈ nbhd2 (axisSupportLift 2 d.support) :=
      mem_nbhd2_of_sqStarDist_le hc (by simp [z, sqStarDist_eq_supDist])
    have hq : columnReferenceFace φ.1 z ∈ P :=
      ha (interfaceProposedGroup_verticalFootprint_subset a e
        (interfaceBaseAssignedFootprint_columnFace a.history.lower a.history.verticalDefects e z hz))
    have href := interfaceComponents_referenceColumn_eq hφ hψ P hP z hq c.2.2
    rw [hnew, hold, hcfg]
    simpa [z, axisPlanePoint] using congrArg (fun v => d.configuration c ≠ v) href.symm
  · have hnewOff : ∀ d ∈ b.history.verticalDefects, axisPlanePoint 2 c ∉ axisSupportLift 2 d.support := by
      intro d hd hc
      change d ∈ interfaceComponentsTransportVerticalFamily a hψ P ha hP at hd
      rcases Finset.mem_image.mp hd with ⟨e, _, rfl⟩
      exact hs ⟨e.val, e.property, by simpa using hc⟩
    rw [b.history.interfaceIsPatch, a.history.interfaceIsPatch,
      combineAxisDefectFamily_eq_off_support _ _ c hnewOff,
      combineAxisDefectFamily_eq_off_support _ _ c (by intro d hd hc; exact hs ⟨d, hd, hc⟩)]
    exact (transportedLowerStages_disagree_iff a hψ P ha hP (c.1, c.2.1) c.2.2).2

private theorem transportedExpandedPattern_eq
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace) (ha : interfaceProposedGroupFootprint a ⊆ P)
    (hP : P ⊆ orientedReferenceFaces ψ.1)
    (hExpanded : interfaceExpandedFootprint a.history a.component ⊆ orientedReferenceFaces ψ.1) :
    interfacePerturbedExpandedPattern (interfaceComponentsTransportGroup a hψ P ha hP) =
      interfacePerturbedExpandedPattern a := by
  let b := interfaceComponentsTransportGroup a hψ P ha hP
  have hbase := congrArg projectedFootprintTriangleSupport
    (interfaceComponentsTransportGroup_footprint a hψ P ha hP)
  have hi : projectCubeSet {c | b.history.lower.intermediate c ≠ ψ.1 c} =
      projectCubeSet {c | a.history.lower.intermediate c ≠ φ.1 c} := by
    apply congrArg projectCubeSet
    ext c
    exact (transportedLowerStages_disagree_iff a hψ P ha hP (c.1, c.2.1) c.2.2).1
  have hf : projectCubeSet {c | b.history.lower.finalSurface c ≠ ψ.1 c} =
      projectCubeSet {c | a.history.lower.finalSurface c ≠ φ.1 c} := by
    apply congrArg projectCubeSet
    ext c
    exact (transportedLowerStages_disagree_iff a hψ P ha hP (c.1, c.2.1) c.2.2).2
  have hI : projectCubeSet {c | b.history.interface c ≠ ψ.1 c} =
      projectCubeSet {c | a.history.interface c ≠ φ.1 c} := by
    apply congrArg projectCubeSet
    ext c
    exact transportedInterface_disagree_iff a hψ P ha hP c
  have hinput : interfaceExpandedFootprintInput b.history b.component =
      interfaceExpandedFootprintInput a.history a.component := by
    unfold interfaceExpandedFootprintInput
    dsimp only
    rw [(interfaceMarkedGas_atom_restrictedLower b).1, (interfaceMarkedGas_atom_restrictedLower b).2,
      interfaceRestrictedInterface_atom, (interfaceMarkedGas_atom_restrictedLower a).1,
      (interfaceMarkedGas_atom_restrictedLower a).2, interfaceRestrictedInterface_atom]
    have hbase' : projectedFootprintTriangleSupport
        (interfaceBaseFootprintComponents b.history.lower b.history.verticalDefects b.component).1 =
      projectedFootprintTriangleSupport
        (interfaceBaseFootprintComponents a.history.lower a.history.verticalDefects a.component).1 := hbase
    rw [hbase', hi, hf, hI]
  apply Finset.coe_injective
  simp only [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset]
  let S := interfaceExpandedFootprintInput a.history a.component
  change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceReferenceTilingClosure ψ.1 (interfaceExpandedFootprintInput b.history b.component) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' interfaceReferenceTilingClosure φ.1 S
  rw [hinput]
  apply Set.Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨v, hvq, hvS⟩ := hq.2
    obtain ⟨r, hr, hvr⟩ := interfaceReferenceTilingClosure_covers hφ S hvS
    have heq := referenceFaceOrbit_eq_of_triangleOrbit ψ hψ q r hq.1
      (hExpanded hr) v v hvq (by simpa [projectedPlaquetteTriangles] using hvr) rfl
    exact ⟨r, hr, heq.symm⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨hExpanded hq, hq.2⟩, rfl⟩

/-- An aligned physical window transports the actual expanded component and its
lower-cover incidence slices, preserving their projected tiles. -/
theorem interfaceRgActualReference_shiftedAtom_of_alignment
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (K : ℤ)
    (hK : sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) P) :
  ∀ (g : (interfaceMarkedGasData U hn M β t).Config),
    (interfaceMarkedGasData U hn M β t).pattern g ⊆ interfaceRgPatternFaces M P →
    ∀ (B : InterfaceGasComp M), Sum.inl B ∈ g.support →
    (∀ a : ↥B.1,
      let shifted := interfaceMarkedGas_actualDiagonalAtom M a.1 K
      interfaceExpandedFootprint shifted.history shifted.component ⊆
        sosSmallLocality_faceWindow (interfaceReferenceSurface N) P) ∧
    ∃ (D : InterfaceGasComp N) (e : ↥B.1 ↪ InterfaceAtomOf N),
      D.1 = B.1.attach.map e ∧
      interfaceExpandedComponentPattern N D.1 =
        (interfaceExpandedComponentPattern M B.1).image (fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
          ((q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)) ∧
      (InterfaceExpandedComponentLowCost β N D.1 ↔ InterfaceExpandedComponentLowCost β M B.1) ∧
      ∀ a : ↥B.1,
        interfaceProposedGroupFootprint (e a) =
          sosLocalityFaceShift (K,K,K) '' interfaceProposedGroupFootprint a.1 ∧
        interfaceProposedGroupEnergy (e a) = interfaceProposedGroupEnergy a.1 ∧
        interfacePerturbedExpandedPattern (e a) =
          interfacePerturbedExpandedPattern (interfaceMarkedGas_actualDiagonalAtom M a.1 K) ∧
        (∃ eLower : (historyOverlapGraph a.1.history.lower).ConnectedComponent ≃
            (historyOverlapGraph (e a).history.lower).ConnectedComponent,
          ∀ C, Set.range (fun i : SosStackCoverActualPieceIndex a.1.history.lower C =>
              projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.1.history.lower C i)) =
            Set.range (fun j : SosStackCoverActualPieceIndex (e a).history.lower (eLower C) =>
              projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces
                (e a).history.lower (eLower C) j))) ∧
        InterfaceRgDiagonalAtomMatch K a.1 (e a) ∧
        ∀ L : ℝ, 1 < L →
          (∀ J, Sum.inr J ∈ atomPieces a.1 → L ≤ (J.length : ℝ) →
            ∃ R, Sum.inr R ∈ atomPieces (e a) ∧ L ≤ (R.length : ℝ) ∧
              projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) ∧
          (∀ R, Sum.inr R ∈ atomPieces (e a) → L ≤ (R.length : ℝ) →
            ∃ J, Sum.inr J ∈ atomPieces a.1 ∧ L ≤ (J.length : ℝ) ∧
              projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) := by
  intro g hg B hB
  let window := sosSmallLocality_faceWindow (interfaceReferenceSurface N) P
  let shift := fun a : ↥B.1 => interfaceMarkedGas_actualDiagonalAtom M a.1 K
  have hExpanded (a : ↥B.1) :
      interfaceExpandedFootprint (shift a).history (shift a).component ⊆ window := by
    change interfaceExpandedFootprint (interfaceMarkedGas_actualDiagonalAtom M a.1 K).history
      (interfaceMarkedGas_actualDiagonalAtom M a.1 K).component ⊆ _
    rw [interfaceMarkedGas_actualDiagonal_expandedFootprint]
    rintro _ ⟨q, hq, rfl⟩
    have hqa : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        interfacePerturbedExpandedPattern a.1 := by
      rw [interfacePerturbedExpandedPattern, Set.Finite.mem_toFinset]
      exact ⟨q, hq, rfl⟩
    have hqB : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        interfaceExpandedComponentPattern M B.1 := Finset.mem_biUnion.mpr ⟨a.1, a.2, hqa⟩
    have hqg : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        (interfaceMarkedGasData U hn M β t).pattern g := by
      simp only [GasData.pattern, Finset.mem_biUnion]
      exact ⟨Sum.inl B, hB, interfaceWitnessEnlargement_cover U β M B.1 hqB⟩
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (hg hqg)
    have href := interfaceExpandedFootprint_subset_reference a.1.history a.1.component hq
    have htile : sosLocalityFacePeriodicTile n Θ₁ Θ₂ q ∈ P := by
      rw [← sosSmallLocality_tileMap_eq_face s q href heq (hφ := sosPhysicalImageReference_monotone M)]
      exact (Finset.mem_filter.mp hs).2
    have hqW : q ∈ sosSmallLocality_faceWindow (interfaceReferenceSurface M) P :=
      ⟨href, htile⟩
    have hshifted := Set.mem_image_of_mem (sosLocalityFaceShift (K,K,K)) hqW
    rw [hK] at hshifted
    exact hshifted
  have hsubset (a : ↥B.1) : interfaceProposedGroupFootprint (shift a) ⊆ window :=
    (interfaceExpandedFootprint_old_subset (shift a).history (shift a).component).trans (hExpanded a)
  have hshiftWindow : window ⊆ orientedReferenceFaces
      (sosMixedLiftTranslateReference K (interfaceReferenceSurface M)).1 := by
    change sosSmallLocality_faceWindow (interfaceReferenceSurface N) P ⊆
      orientedReferenceFaces (sosMixedLiftTranslateConfiguration K (interfaceReferenceSurface M).1)
    rw [← hK, ← sosMixedLiftTranslate_orientedReferenceFaces]
    exact Set.image_mono fun _ hq => hq.1
  have hNWindow : window ⊆ orientedReferenceFaces (interfaceReferenceSurface N).1 :=
    fun _ hq => hq.1
  let transport := interfaceComponentsLocalGroupEquiv
    (hφ := sosMixedLiftTranslate_monotone K (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M))
    window (sosPhysicalImageReference_monotone N) hshiftWindow hNWindow
  let f := fun a : ↥B.1 => (transport ⟨shift a, hsubset a⟩).1
  have hf : Function.Injective f := by
    intro a b hab
    have he := transport.injective (Subtype.ext hab)
    apply Subtype.ext
    exact interfaceMarkedGas_actualDiagonalAtom_injective M K (congrArg Subtype.val he)
  have htransport (a : ↥B.1) :
      interfaceProposedGroupFootprint (f a) =
          sosLocalityFaceShift (K,K,K) '' interfaceProposedGroupFootprint a.1 ∧
        interfaceProposedGroupEnergy (f a) = interfaceProposedGroupEnergy a.1 ∧
        interfacePerturbedExpandedPattern (f a) = interfacePerturbedExpandedPattern (shift a) ∧
        (∃ eLower : (historyOverlapGraph a.1.history.lower).ConnectedComponent ≃
            (historyOverlapGraph (f a).history.lower).ConnectedComponent,
          ∀ C, Set.range (fun i : SosStackCoverActualPieceIndex a.1.history.lower C =>
              projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.1.history.lower C i)) =
            Set.range (fun j : SosStackCoverActualPieceIndex (f a).history.lower (eLower C) =>
              projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces
                (f a).history.lower (eLower C) j))) ∧
        InterfaceRgDiagonalAtomMatch K a.1 (f a) ∧
        ∀ L : ℝ, 1 < L →
          (∀ J, Sum.inr J ∈ atomPieces a.1 → L ≤ (J.length : ℝ) →
            ∃ R, Sum.inr R ∈ atomPieces (f a) ∧ L ≤ (R.length : ℝ) ∧
              projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) ∧
          (∀ R, Sum.inr R ∈ atomPieces (f a) → L ≤ (R.length : ℝ) →
            ∃ J, Sum.inr J ∈ atomPieces a.1 ∧ L ≤ (J.length : ℝ) ∧
              projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) := by
    have hfa : f a = interfaceComponentsTransportGroup (shift a)
        (sosPhysicalImageReference_monotone N) window (hsubset a) hNWindow := rfl
    rw [hfa]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (interfaceComponentsTransportGroup_footprint (shift a)
        (sosPhysicalImageReference_monotone N) window (hsubset a) hNWindow).trans
          (interfaceMarkedGas_actualDiagonalAtom_footprint M a.1 K).symm
    · exact (interfaceComponentsTransportGroup_energy (shift a)
        (sosPhysicalImageReference_monotone N) window (hsubset a) hNWindow).trans
          (interfaceMarkedGas_actualDiagonalAtom_energy M a.1 K)
    · exact transportedExpandedPattern_eq (shift a) (sosPhysicalImageReference_monotone N)
        window (hsubset a) hNWindow ((hExpanded a).trans hNWindow)
    · let eShift := interfaceMarkedGas_actualDiagonalLowerComponentEquiv M a.1 K
      let ePatch := interfaceComponentsTransportLowerComponentEquiv (shift a)
        (sosPhysicalImageReference_monotone N) window (hsubset a) hNWindow
      refine ⟨eShift.trans ePatch, ?_⟩
      intro C
      refine Eq.trans ?_ (interfaceLower_assembledSlices_of_referenceTransport
        (sosPhysicalImageReference_monotone N) (shift a) (eShift C) window (hsubset a) hNWindow)
      ext T
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨sosMixedTranslateActualPieceIndexEquiv K a.1.history.lower C i,
          (interfaceMarkedGas_actualDiagonalLower_slices M a.1 K C i).symm⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨i, rfl⟩ := (sosMixedTranslateActualPieceIndexEquiv K a.1.history.lower C).surjective j
        exact ⟨i, interfaceMarkedGas_actualDiagonalLower_slices M a.1 K C i⟩
    · intro c
      have hlo := transportedLowerStages_disagree_iff (shift a)
        (sosPhysicalImageReference_monotone N) window (hsubset a) hNWindow
        ((c + (K,K,K)).1, (c + (K,K,K)).2.1) (c + (K,K,K)).2.2
      have hIf := transportedInterface_disagree_iff (shift a)
        (sosPhysicalImageReference_monotone N) window (hsubset a) hNWindow (c + (K,K,K))
      have hs : c + (K,K,K) - sosMixedLiftTranslation K = c := add_sub_cancel_right c (K,K,K)
      refine ⟨hlo.1.trans ?_, hlo.2.trans ?_, hIf.trans ?_⟩
      all_goals
        change sosMixedLiftTranslateConfiguration K _ (c + (K,K,K)) ≠
          sosMixedLiftTranslateConfiguration K (interfaceReferenceSurface M).1 (c + (K,K,K)) ↔ _
        simp only [sosMixedLiftTranslateConfiguration_apply, hs]
    · exact interfaceDiagonalAtom_retainedRows_of_referenceTransport
        (sosPhysicalImageReference_monotone N) M a.1 K window (hsubset a) hNWindow
  let shiftFace : InterfaceFaceOf n Θ₁ Θ₂ → InterfaceFaceOf n Θ₁ Θ₂ :=
    fun q => ((q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)
  have hshiftFace : Function.Injective shiftFace := by
    intro q r h
    have hbase := congrArg (fun f : InterfaceFaceOf n Θ₁ Θ₂ => f.1.1) h
    have hnormal := congrArg (fun f : InterfaceFaceOf n Θ₁ Θ₂ => f.1.2) h
    have hside := congrArg (fun f : InterfaceFaceOf n Θ₁ Θ₂ => f.2) h
    exact Prod.ext (Prod.ext (add_right_cancel hbase) hnormal) hside
  have hproject (S : Set OrientedReferenceFace) :
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          (sosLocalityFaceShift (K,K,K) '' S) =
        shiftFace '' (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' S) := by
    rw [Set.image_image, Set.image_image]
    apply congrArg (fun e : OrientedReferenceFace → InterfaceFaceOf n Θ₁ Θ₂ => e '' S)
    funext q
    change (((QuotientAddGroup.mk (q.1.1 + (K,K,K)) :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)), q.1.2), q.2) =
        ((QuotientAddGroup.mk q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)
    rw [QuotientAddGroup.mk_add]
  have hbase (a : ↥B.1) : interfaceBudgetComponentProjectedFootprint (f a) =
      shiftFace '' interfaceBudgetComponentProjectedFootprint a.1 := by
    unfold interfaceBudgetComponentProjectedFootprint
    rw [(htransport a).1]
    exact hproject _
  have hpattern (a : ↥B.1) : interfacePerturbedExpandedPattern (f a) =
      (interfacePerturbedExpandedPattern a.1).image shiftFace := by
    apply Finset.coe_injective
    rw [(htransport a).2.2.1, Finset.coe_image]
    simp only [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset]
    rw [interfaceMarkedGas_actualDiagonal_expandedFootprint]
    exact hproject _
  let e : ↥B.1 ↪ InterfaceAtomOf N := ⟨f, hf⟩
  let D := B.1.attach.map e
  have hcompat : InterfaceAtomsCompatible D := by
    intro x hx y hy hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
    change Disjoint (interfaceBudgetComponentProjectedFootprint (f a))
      (interfaceBudgetComponentProjectedFootprint (f b))
    rw [hbase, hbase]
    apply Set.disjoint_image_of_injective hshiftFace
    exact B.2.2.1 a.1 a.2 b.1 b.2 (fun h => hne (congrArg f (Subtype.ext h)))
  let v : ↥B.1 ↪ InterfaceAtomOf M := ⟨Subtype.val, Subtype.val_injective⟩
  have hv : Finset.univ.map v = B.1 := by ext a; simp [v]
  have he : Finset.univ.map e = D := by
    ext a
    simp [D]
  have hm := interfacePerturbedMixedComponents_map_of_overlap v
    (fun a : ↥B.1 => interfacePerturbedExpandedPattern a.1)
    interfacePerturbedExpandedPattern Finset.univ (by simp [v])
  have hn' := interfacePerturbedMixedComponents_map_of_overlap e
    (fun a : ↥B.1 => interfacePerturbedExpandedPattern a.1)
    interfacePerturbedExpandedPattern Finset.univ (by
      intro a _ b _
      change Disjoint (interfacePerturbedExpandedPattern (f a)) (interfacePerturbedExpandedPattern (f b)) ↔ _
      rw [hpattern, hpattern, Finset.disjoint_image hshiftFace])
  have hs : mixedComponents (fun a : ↥B.1 => interfacePerturbedExpandedPattern a.1) Finset.univ =
      {Finset.univ} := by
    apply Finset.map_injective (Finset.mapEmbedding v).toEmbedding
    rw [Finset.map_singleton, ← hm]
    change mixedComponents interfacePerturbedExpandedPattern (Finset.univ.map v) = {Finset.univ.map v}
    rw [hv]
    exact B.2.2.2
  have hsingle : interfacePerturbedExpandedComponents D = {D} := by
    change mixedComponents interfacePerturbedExpandedPattern D = _
    rw [← he, hn', hs]
    rfl
  have hDne : D.Nonempty := by
    obtain ⟨a, ha⟩ := B.2.1
    exact ⟨e ⟨a, ha⟩, Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hDP : interfaceExpandedComponentPattern N D =
      (interfaceExpandedComponentPattern M B.1).image shiftFace := by
    ext q
    simp only [interfaceExpandedComponentPattern, EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion]
    constructor
    · rintro ⟨b, hb, hq⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hb
      change q ∈ interfacePerturbedExpandedPattern (f a) at hq
      rw [hpattern] at hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image.mpr ⟨r, Finset.mem_biUnion.mpr ⟨a.1, a.2, hr⟩, rfl⟩
    · intro hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨a, ha, hr⟩ := Finset.mem_biUnion.mp hr
      let a' : ↥B.1 := ⟨a, ha⟩
      refine ⟨e a', Finset.mem_map.mpr ⟨a', Finset.mem_attach _ _, rfl⟩, ?_⟩
      change shiftFace r ∈ interfacePerturbedExpandedPattern (f a')
      rw [hpattern]
      exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
  have henergy : interfaceExpandedComponentExcess N D = interfaceExpandedComponentExcess M B.1 := by
    unfold interfaceExpandedComponentExcess
    rw [show D = B.1.attach.map e from rfl, Finset.sum_map]
    calc
      _ = ∑ a ∈ B.1.attach, interfaceProposedGroupEnergy a.1 :=
        Finset.sum_congr rfl fun a _ => (htransport a).2.1
      _ = _ := Finset.sum_attach B.1 interfaceProposedGroupEnergy
  refine ⟨hExpanded, ⟨D, hDne, hcompat, hsingle⟩, e, rfl, hDP, ?_, htransport⟩
  unfold InterfaceExpandedComponentLowCost
  rw [henergy, hDP, Finset.card_image_of_injective _ hshiftFace]

/-- The single alignment shift sends every selected atom's assigned footprint
into the second actual reference and gives a transported atom there. -/
theorem interfaceRgActualReference_shiftedAtom_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hM : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend)
    (hN : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface N)
        (sosPhysicalImageReference_monotone N)).matching.descend) :
    ∃ K : ℤ,
      sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
        sosSmallLocality_faceWindow (interfaceReferenceSurface N) P ∧
      ∀ (g : (interfaceMarkedGasData U hn M β t).Config),
        (interfaceMarkedGasData U hn M β t).pattern g ⊆ interfaceRgPatternFaces M P →
        ∀ (B : InterfaceGasComp M), Sum.inl B ∈ g.support →
        (∀ a : ↥B.1,
          let shifted := interfaceMarkedGas_actualDiagonalAtom M a.1 K
          interfaceExpandedFootprint shifted.history shifted.component ⊆
            sosSmallLocality_faceWindow (interfaceReferenceSurface N) P) ∧
        ∃ (D : InterfaceGasComp N) (e : ↥B.1 ↪ InterfaceAtomOf N),
          D.1 = B.1.attach.map e ∧
          (InterfaceExpandedComponentLowCost β N D.1 ↔ InterfaceExpandedComponentLowCost β M B.1) ∧
          ∀ a : ↥B.1,
            interfaceProposedGroupFootprint (e a) =
              sosLocalityFaceShift (K,K,K) '' interfaceProposedGroupFootprint a.1 ∧
            interfaceProposedGroupEnergy (e a) = interfaceProposedGroupEnergy a.1 ∧
            interfacePerturbedExpandedPattern (e a) =
              interfacePerturbedExpandedPattern (interfaceMarkedGas_actualDiagonalAtom M a.1 K) := by
  obtain ⟨K, hK⟩ := interfaceRgActualReference_faceWindow_alignment M N P hM hN
  refine ⟨K, hK, ?_⟩
  intro g hg B hB
  obtain ⟨hExpanded, D, e, he, _, hcost, ha⟩ :=
    interfaceRgActualReference_shiftedAtom_of_alignment U hn M N β t P K hK g hg B hB
  exact ⟨hExpanded, D, e, he, hcost, fun a => ⟨(ha a).1, (ha a).2.1, (ha a).2.2.1⟩⟩

/-- Actual expanded components transported along a common pattern's diagonal
alignment admit a witness exactly when their source component does. -/
theorem interfaceRgActualReference_witness_exists_diagonal :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)).matching.descend →
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface N)
            (sosPhysicalImageReference_monotone N)).matching.descend →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ K : ℤ,
          sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
            sosSmallLocality_faceWindow (interfaceReferenceSurface N) P ∧
          ∀ (g : (interfaceMarkedGasData U hn M β t).Config),
            (interfaceMarkedGasData U hn M β t).pattern g ⊆ interfaceRgPatternFaces M P →
            ∀ (B : InterfaceGasComp M), Sum.inl B ∈ g.support →
            ∃ (D : InterfaceGasComp N) (e : ↥B.1 ↪ InterfaceAtomOf N),
              D.1 = B.1.attach.map e ∧
              (∀ a : ↥B.1, interfacePerturbedExpandedPattern (e a) =
                interfacePerturbedExpandedPattern (interfaceMarkedGas_actualDiagonalAtom M a.1 K)) ∧
              ((∃ W, InterfaceWitnessAt U β M B.1 W) ↔ ∃ W, InterfaceWitnessAt U β N D.1 W) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceWitnessAt_exists_iff_lowCost
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys
  obtain ⟨K, hK, htransport⟩ := interfaceRgActualReference_shiftedAtom_transport U hn M N β t P hM hN
  refine ⟨K, hK, ?_⟩
  intro g hg B hB
  obtain ⟨_, D, e, he, hcost, ha⟩ := htransport g hg B hB
  have hconn (A : RootingVolumeTorusTiling n Θ₁ Θ₂) (C : InterfaceGasComp A) :
      ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
        (↑(interfaceExpandedComponentPattern A C.1) : Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected := by
    have hmem : C.1 ∈ interfacePerturbedExpandedComponents C.1 := by
      rw [C.2.2.2]
      exact Finset.mem_singleton_self _
    have h := interfaceExpandedComponentPattern_footprint_connected C.1 hmem
    rw [interfaceFaceFootprint_coe] at h
    exact h
  have hm := hβ₀ U β hβ M B.1 B.2.2.1 (hconn M B) hsys
  have hn' := hβ₀ U β hβ N D.1 D.2.2.1 (hconn N D) hsys
  exact ⟨D, e, he, fun a => (ha a).2.2, hm.trans (hcost.symm.trans hn'.symm)⟩

end

end TiltedIsing.Impl.RG
