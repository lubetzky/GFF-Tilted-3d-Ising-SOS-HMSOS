-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualCover
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasCoverRows
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasReferenceSlices
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternSupport
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasCommonPatternTransport

/-! # Actual lower incidence slices under a reference change -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- For a lower component of an actual gas object, isolation followed by the
reference transport preserves the range of projected incidence slices. The
comparison reference must contain the component's physical footprint. -/
theorem interfaceMarkedGas_actualLower_slices_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (_hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (_ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hN : historyFootprint a.history.lower C ⊆
      orientedReferenceFaces (interfaceReferenceSurface N).1) :
    let h := a.history.lower
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory h (fun D => D = C),
        sosEnlargedIsolatedComponent h C, sosEnlargedIsolatedComponent_mem h C⟩
    let P := historyFootprint h C
    let Y := sosPositiveLocality_componentHistoryTransport (hψ := sosPhysicalImageReference_monotone N) X P
      (sosEnlargedIsolatedComponent_footprint h C) hN
    Set.range (fun i : SosStackCoverActualPieceIndex h C =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces h C i)) =
    Set.range (fun j : SosStackCoverActualPieceIndex Y.history Y.component =>
      projectedPieceTiles n Θ₁ Θ₂
        (sosStackCoverComponentPeriodicPieces Y.history Y.component j)) := by
  exact interfaceLower_projectedSlices_of_referenceTransport (sosPhysicalImageReference_monotone N) a C hN

/-- Containment of an actual gas pattern in another reference patch supplies the
physical footprint premise for every lower component of its constituent atoms. -/
theorem interfaceMarkedGas_actualLower_footprint_subset_reference
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    historyFootprint a.history.lower C ⊆
      orientedReferenceFaces (interfaceReferenceSurface N).1 := by
  intro q hq
  have hqa : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
      interfacePerturbedExpandedPattern a :=
    interfacePerturbedExpandedPattern_contains_old a
      ⟨q, interfaceProposedGroup_lowerFootprint_subset a C hq, rfl⟩
  have hqB : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
      interfaceExpandedComponentPattern M B.1 :=
    Finset.mem_biUnion.mpr ⟨a, ha, hqa⟩
  have hqg : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
      (interfaceMarkedGasData U hn M β t).pattern g := by
    simp only [GasData.pattern, Finset.mem_biUnion]
    exact ⟨Sum.inl B, hB, interfaceWitnessEnlargement_cover U β M B.1 hqB⟩
  have hqN := hpatch hqg
  rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at hqN
  exact (mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ (interfaceReferenceSurface N).2.choose
    (interfaceReferenceSurface N).1 (interfaceReferenceSurface N).2.choose_spec q).mp hqN

/-- The actual lower slice correspondence applies whenever the whole gas pattern
is contained in the comparison reference patch. -/
theorem interfaceMarkedGas_actualLower_slices_of_pattern_subset_reference
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let h := a.history.lower
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory h (fun D => D = C),
        sosEnlargedIsolatedComponent h C, sosEnlargedIsolatedComponent_mem h C⟩
    let P := historyFootprint h C
    let hN := interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch
    let Y := sosPositiveLocality_componentHistoryTransport (hψ := sosPhysicalImageReference_monotone N) X P
      (sosEnlargedIsolatedComponent_footprint h C) hN
    Set.range (fun i : SosStackCoverActualPieceIndex h C =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces h C i)) =
    Set.range (fun j : SosStackCoverActualPieceIndex Y.history Y.component =>
      projectedPieceTiles n Θ₁ Θ₂
        (sosStackCoverComponentPeriodicPieces Y.history Y.component j)) := by
  exact interfaceMarkedGas_actualLower_slices_transport U hn M N β t g B hB a ha C _

/-- A common reference-face patch has the same quotient tiles on either reference. -/
theorem interfaceMarkedGas_commonPatch_tiles_eq
    {n Θ₁ Θ₂ : ℕ+} (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hM : P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
    (hN : P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P =
      faceSetTiles (interfaceReferenceSurface N) (sosPhysicalImageReference_monotone N) P := by
  ext x
  constructor <;> intro hx
  · obtain ⟨s, hs, rfl⟩ := mem_faceSetTiles.mp hx
    have hq := hN hs
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at hq
    let s' : SosStackCoverTile n Θ₁ Θ₂ (interfaceReferenceSurface N) := ⟨s.1, hq⟩
    refine mem_faceSetTiles.mpr ⟨s', hs, ?_⟩
    obtain ⟨q, hqM, heq⟩ := s.2
    have hqN := (mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ (interfaceReferenceSurface N).2.choose
      (interfaceReferenceSurface N).1 (interfaceReferenceSurface N).2.choose_spec q).mp (heq ▸ hq)
    rw [tileMap_eq_faceTile s' hqN heq, tileMap_eq_faceTile s hqM heq]
  · obtain ⟨s, hs, rfl⟩ := mem_faceSetTiles.mp hx
    have hq := hM hs
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at hq
    let s' : SosStackCoverTile n Θ₁ Θ₂ (interfaceReferenceSurface M) := ⟨s.1, hq⟩
    refine mem_faceSetTiles.mpr ⟨s', hs, ?_⟩
    obtain ⟨q, hqN, heq⟩ := s.2
    have hqM := (mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ (interfaceReferenceSurface M).2.choose
      (interfaceReferenceSurface M).1 (interfaceReferenceSurface M).2.choose_spec q).mp (heq ▸ hq)
    rw [tileMap_eq_faceTile s' hqM heq, tileMap_eq_faceTile s hqN heq]

/-- The actual gas pattern supplies the common patch required by witness
enlargement transport whenever it lies on the comparison reference. -/
theorem interfaceMarkedGas_actualWitness_common_patch
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B.1 W) :
    ∃ P : Finset (InterfaceFaceOf n Θ₁ Θ₂),
      P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) ∧
      P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) ∧
      W ⊆ faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P ∧
      W ⊆ faceSetTiles (interfaceReferenceSurface N) (sosPhysicalImageReference_monotone N) P := by
  let P := (interfaceMarkedGasData U hn M β t).pattern g
  have hPM : P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) :=
    interfaceMarkedGas_pattern_subset_patch U hn M β t g
  have hWM : W ⊆ faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) P := by
    rw [← faceSetTiles_enlargement_of_witness M U β B.1 hW]
    apply faceSetTiles_mono
    intro q hq
    simp only [P, GasData.pattern, Finset.mem_biUnion]
    exact ⟨Sum.inl B, hB, hq⟩
  refine ⟨P, hPM, hpatch, hWM, ?_⟩
  rw [← interfaceMarkedGas_commonPatch_tiles_eq M N P hPM hpatch]
  exact hWM

/-- Every actual atom's whole assigned footprint belongs to a comparison reference
containing the gas pattern, including the third-stage footprints. -/
theorem interfaceMarkedGas_actualAtom_footprint_subset_reference
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    interfaceProposedGroupFootprint a ⊆ orientedReferenceFaces (interfaceReferenceSurface N).1 := by
  intro q hq
  have hqa : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
      interfacePerturbedExpandedPattern a :=
    interfacePerturbedExpandedPattern_contains_old a ⟨q, hq, rfl⟩
  have hqB : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
      interfaceExpandedComponentPattern M B.1 := Finset.mem_biUnion.mpr ⟨a, ha, hqa⟩
  have hqg : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
      (interfaceMarkedGasData U hn M β t).pattern g := by
    simp only [GasData.pattern, Finset.mem_biUnion]
    exact ⟨Sum.inl B, hB, interfaceWitnessEnlargement_cover U β M B.1 hqB⟩
  have hqN := hpatch hqg
  rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at hqN
  exact (mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ (interfaceReferenceSurface N).2.choose
    (interfaceReferenceSurface N).1 (interfaceReferenceSurface N).2.choose_spec q).mp hqN

/-- Transport of each actual third-stage defect preserves its support when the
gas pattern lies on the second reference. -/
theorem interfaceMarkedGas_actualVertical_transport_support
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (d : ↥a.history.verticalDefects) :
    (interfaceComponentsTransportVerticalDefect a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch) d).support =
      d.val.support := by
  exact interfaceComponentsTransportVerticalDefect_support a _ _ _ _ d

/-- The transported actual defect has exactly the same third-stage slot set.
Thus the dot and wall cover uses the same valid indices on both references. -/
theorem interfaceMarkedGas_actualVertical_transport_slots
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (d : ↥a.history.verticalDefects) :
    axisDefectStackCoverSlots (interfaceComponentsTransportVerticalDefect a
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a)
      (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch) d) =
      axisDefectStackCoverSlots d.val := by
  have hs := interfaceMarkedGas_actualVertical_transport_support U hn M N β t g B hB a ha hpatch d
  simp only [axisDefectStackCoverSlots, hs]

theorem interfaceMarkedGas_actualVertical_transport_valid
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (d : ↥a.history.verticalDefects) (i : VSlot n Θ₁ Θ₂ × Fin 3) :
    ThirdValid (axisDefectStackCoverSlots (interfaceComponentsTransportVerticalDefect a
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a)
      (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch) d)) i ↔
      ThirdValid (axisDefectStackCoverSlots d.val) i := by
  rw [interfaceMarkedGas_actualVertical_transport_slots U hn M N β t g B hB a ha hpatch d]

/-- For an actual gas component the common gas pattern supplies the patch
condition in the witness-enlargement transport criterion. -/
theorem interfaceMarkedGas_actualWitness_enlargement_eq_of_construction
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (D : Finset (InterfaceAtomOf N))
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hpattern : interfaceExpandedComponentPattern M B.1 = interfaceExpandedComponentPattern N D)
    (hexists : (∃ W, InterfaceWitnessAt U β M B.1 W) ↔
      (∃ W, InterfaceWitnessAt U β N D W))
    (hconstruction :
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface M).1)
        (familyTiles B.1) (fun i : ↥(familyPieces B.1) => i.1) (historyLength β) (historyRadius β) =
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface N).1)
        (familyTiles D) (fun i : ↥(familyPieces D) => i.1) (historyLength β) (historyRadius β)) :
    interfaceWitnessEnlargement U β M B.1 = interfaceWitnessEnlargement U β N D := by
  apply interfaceWitnessEnlargement_eq_of_common_face_tiles U β M N B.1 D hpattern hexists hconstruction
  exact interfaceMarkedGas_actualWitness_common_patch U hn M N β t g B hB hpatch

/-- Valid third-stage indices select the same planar piece after transporting an
actual defect to a reference containing the gas pattern. -/
theorem interfaceMarkedGas_actualVertical_transport_piece
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (d : ↥a.history.verticalDefects) (i : VSlot n Θ₁ Θ₂ × Fin 3)
    (hi : ThirdValid (axisDefectStackCoverSlots d.val) i) :
    thirdPieceOf (interfaceReferenceSurface M).1 i =
      thirdPieceOf (interfaceReferenceSurface N).1 i := by
  let P := interfaceProposedGroupFootprint a
  have hP : P ⊆ orientedReferenceFaces (interfaceReferenceSurface N).1 :=
    interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch
  have hne := a.history.verticalNonempty d.val d.property
  have hcol (z : Square) (hz : z ∈ thirdSlotRegion (axisDefectStackCoverSlots d.val)) :
      ∀ k : ℤ, (interfaceReferenceSurface M).1 (z.1, z.2, k) =
        (interfaceReferenceSurface N).1 (z.1, z.2, k) := by
    have hz' : z ∈ nbhd2 (axisSupportLift 2 d.val.support) := by
      rwa [nbhd2_axisSupportLift_eq_slotRegion d.val hne]
    have hq := interfaceBaseAssignedFootprint_columnFace
      a.history.lower a.history.verticalDefects d z hz'
    have hqP : columnReferenceFace (interfaceReferenceSurface M).1 z ∈ P :=
      interfaceProposedGroup_verticalFootprint_subset a d hq
    exact interfaceComponents_referenceColumn_eq (sosPhysicalImageReference_monotone M)
      (sosPhysicalImageReference_monotone N) P hP z hqP
  have hh (z : Square) (hz : z ∈ thirdSlotRegion (axisDefectStackCoverSlots d.val)) :
      TiltedIsing.columnHeight (interfaceReferenceSurface M).1 z =
        TiltedIsing.columnHeight (interfaceReferenceSurface N).1 z := by
    have h := hcol z hz
    have hM := referenceGraph (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
    have hN := referenceGraph (interfaceReferenceSurface N) (sosPhysicalImageReference_monotone N)
    have h₁ := h (TiltedIsing.columnHeight (interfaceReferenceSurface M).1 z)
    have h₂ := h (TiltedIsing.columnHeight (interfaceReferenceSurface N).1 z)
    rw [hM, hN] at h₁ h₂
    simp only [decide_eq_decide] at h₁ h₂
    omega
  have hx : slotRep i.1 ∈ thirdSlotRegion (axisDefectStackCoverSlots d.val) := by
    simp only [thirdSlotRegion, Set.mem_setOf_eq, mk_slotRep]
    exact hi.1
  by_cases hk : i.2 = 0
  · simp [thirdPieceOf, hk, verticalDotEdge, hh _ hx]
  · have hy : verticalNeighbor (slotRep i.1) (kindWall i.2) ∈
        thirdSlotRegion (axisDefectStackCoverSlots d.val) := by
      simpa only [thirdSlotRegion, Set.mem_setOf_eq] using hi.2.resolve_left hk
    simp [thirdPieceOf, hk, verticalWallRow, hh _ hx, hh _ hy]

/-- The entire third-stage cover of an actual defect is preserved by reference transport. -/
theorem interfaceMarkedGas_actualVertical_transport_cover
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (d : ↥a.history.verticalDefects) :
    thirdStagePieces (interfaceReferenceSurface M).1 (axisDefectStackCoverSlots d.val) =
      thirdStagePieces (interfaceReferenceSurface N).1
        (axisDefectStackCoverSlots (interfaceComponentsTransportVerticalDefect a
          (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a)
          (Set.Subset.refl _)
          (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch) d)) := by
  rw [interfaceMarkedGas_actualVertical_transport_slots U hn M N β t g B hB a ha hpatch d]
  ext p
  simp only [mem_thirdStagePieces_iff]
  constructor
  · rintro ⟨i, hi, hp⟩
    exact ⟨i, hi, (interfaceMarkedGas_actualVertical_transport_piece U hn M N β t g B hB a ha hpatch d i hi).symm.trans hp⟩
  · rintro ⟨i, hi, hp⟩
    exact ⟨i, hi, (interfaceMarkedGas_actualVertical_transport_piece U hn M N β t g B hB a ha hpatch d i hi).trans hp⟩

/-- The actual retained rows satisfy the source-side row and tube hypothesis of
`interfacePeriodicEnlargement_eq_of_commonPattern_rows`. -/
theorem interfaceMarkedGas_actualRetainedRows_commonPattern
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B.1 W)
    (J : StraightRow)
    (hJ : Sum.inr J ∈ Set.range (fun i : ↥(familyPieces B.1) => i.1))
    (hL : historyLength β ≤ (J.length : ℝ)) :
    (J.tiles : Set _) ⊆ surfacePlaquetteImage (interfaceReferenceSurface M).1 ∧
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface M).1)
        J (historyRadius β) ⊆
        (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
          ((interfaceMarkedGasData U hn M β t).pattern g) : Set _) := by
  obtain ⟨i, hi⟩ := hJ
  constructor
  · exact (interfaceMarkedGas_actualCover_piece U hn M β t g B hB i).2 J hi
      |>.1
  · exact interfaceMarkedGas_actualRetainedRow_tube_subset_pattern U hn M β t g B hB W hW i J hi hL

/-- Long rows in an actual lower component have matching long projected rows
after transport, independently of the selected representatives. -/
theorem interfaceMarkedGas_actualLower_retainedRows_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hL : 1 < historyLength β) :
    let h := a.history.lower
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory h (fun D => D = C),
        sosEnlargedIsolatedComponent h C, sosEnlargedIsolatedComponent_mem h C⟩
    let Y := sosPositiveLocality_componentHistoryTransport
      (hψ := sosPhysicalImageReference_monotone N) X (historyFootprint h C)
      (sosEnlargedIsolatedComponent_footprint h C)
      (interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch)
    ∀ i J, sosStackCoverComponentPeriodicPieces h C i = Sum.inr J →
      historyLength β ≤ (J.length : ℝ) →
      ∃ j K, sosStackCoverComponentPeriodicPieces Y.history Y.component j = Sum.inr K ∧
        historyLength β ≤ (K.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) =
          projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K) := by
  dsimp only
  intro i J hi hlen
  have hrange := interfaceMarkedGas_actualLower_slices_of_pattern_subset_reference
    U hn M N β t g B hB a ha C hpatch
  have hm : projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) ∈
      Set.range (fun i : SosStackCoverActualPieceIndex a.history.lower C =>
        projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i)) :=
    ⟨i, congrArg (projectedPieceTiles n Θ₁ Θ₂) hi⟩
  rw [hrange] at hm
  obtain ⟨j, hj⟩ := hm
  dsimp only at hj
  have hinj : ∀ i J, sosStackCoverComponentPeriodicPieces a.history.lower C i = Sum.inr J →
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
    intro i J hi
    exact sosStackCoverActualPieceRow_injective _ _ i J hi
  have hcard : historyLength β ≤
      ((projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J)).card : ℝ) := by
    rw [sosSmallLocality_projectedRow_card J (hinj i J hi)]
    exact hlen
  rw [← hj] at hcard
  have hret := (sosSmallLocality_retained_iff_projectedCard _ _ hL
    (fun j K hk => sosStackCoverActualPieceRow_injective _ _ j K hk) j).2 hcard
  obtain ⟨K, hk, hK⟩ := (mem_retainedRows_iff_exists _ _ j).1 hret
  exact ⟨j, K, hk, hK, hj.symm.trans (congrArg (projectedPieceTiles n Θ₁ Θ₂) hk)⟩

/-- Every retained row of the transported actual lower component has a
matching retained row on the original reference. -/
theorem interfaceMarkedGas_actualLower_retainedRows_transport_reverse
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hL : 1 < historyLength β) :
    let h := a.history.lower
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory h (fun D => D = C),
        sosEnlargedIsolatedComponent h C, sosEnlargedIsolatedComponent_mem h C⟩
    let Y := sosPositiveLocality_componentHistoryTransport
      (hψ := sosPhysicalImageReference_monotone N) X (historyFootprint h C)
      (sosEnlargedIsolatedComponent_footprint h C)
      (interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch)
    ∀ j K, sosStackCoverComponentPeriodicPieces Y.history Y.component j = Sum.inr K →
      historyLength β ≤ (K.length : ℝ) →
      ∃ i J, sosStackCoverComponentPeriodicPieces h C i = Sum.inr J ∧
        historyLength β ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) =
          projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K) := by
  dsimp only
  intro j K hj hlen
  have hrange := interfaceMarkedGas_actualLower_slices_of_pattern_subset_reference
    U hn M N β t g B hB a ha C hpatch
  have hm : projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K) ∈
      Set.range (fun j => projectedPieceTiles n Θ₁ Θ₂
        (sosStackCoverComponentPeriodicPieces _ _ j)) :=
    ⟨j, congrArg (projectedPieceTiles n Θ₁ Θ₂) hj⟩
  rw [← hrange] at hm
  obtain ⟨i, hi⟩ := hm
  have hcard : historyLength β ≤
      ((projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K)).card : ℝ) := by
    rw [sosSmallLocality_projectedRow_card K
      (sosStackCoverActualPieceRow_injective _ _ j K hj)]
    exact hlen
  rw [← hi] at hcard
  have hret := (sosSmallLocality_retained_iff_projectedCard _ _ hL
    (fun i J hk => sosStackCoverActualPieceRow_injective _ _ i J hk) i).2 hcard
  obtain ⟨J, hJ, hlenJ⟩ := (mem_retainedRows_iff_exists _ _ i).1 hret
  exact ⟨i, J, hJ, hlenJ, (congrArg (projectedPieceTiles n Θ₁ Θ₂) hJ).symm.trans hi⟩

/-- The transported isolated component is the isolation of the corresponding
component in the assembled lower history. -/
theorem interfaceMarkedGas_actualLower_assembled_isolation
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let hN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch
    let H := interfaceComponentsTransportLowerHistory a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN
    let D := interfaceComponentsTransportLowerComponentEquiv a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN C
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun E => E = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let Y := sosPositiveLocality_componentHistoryTransport
      (hψ := sosPhysicalImageReference_monotone N) X (historyFootprint a.history.lower C)
      (sosEnlargedIsolatedComponent_footprint a.history.lower C)
      (interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch)
    (sosGrouping_componentHistory H D).1 = Y.history := by
  exact interfaceLower_assembledIsolation_of_referenceTransport (sosPhysicalImageReference_monotone N)
    a C (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
    (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)

/-- The assembled transported component has the same projected incidence slices
as the original actual lower component. -/
theorem interfaceMarkedGas_actualLower_assembled_slices
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let hN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch
    let H := interfaceComponentsTransportLowerHistory a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN
    let D := interfaceComponentsTransportLowerComponentEquiv a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN C
    Set.range (fun i : SosStackCoverActualPieceIndex a.history.lower C =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i)) =
    Set.range (fun j : SosStackCoverActualPieceIndex H D =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces H D j)) := by
  exact interfaceLower_assembledSlices_of_referenceTransport (sosPhysicalImageReference_monotone N)
    a C (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
    (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)

/-- Retained rows of the actual assembled lower histories match by projected
incidence tiles in both directions. -/
theorem interfaceMarkedGas_actualLower_assembled_retainedRows
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hL : 1 < historyLength β) :
    let hN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch
    let H := interfaceComponentsTransportLowerHistory a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN
    let D := interfaceComponentsTransportLowerComponentEquiv a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN C
    (∀ i J, sosStackCoverComponentPeriodicPieces a.history.lower C i = Sum.inr J →
      historyLength β ≤ (J.length : ℝ) →
      ∃ j K, sosStackCoverComponentPeriodicPieces H D j = Sum.inr K ∧
        historyLength β ≤ (K.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K)) ∧
    (∀ j K, sosStackCoverComponentPeriodicPieces H D j = Sum.inr K →
      historyLength β ≤ (K.length : ℝ) →
      ∃ i J, sosStackCoverComponentPeriodicPieces a.history.lower C i = Sum.inr J ∧
        historyLength β ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K)) := by
  dsimp only
  have hrange := interfaceMarkedGas_actualLower_assembled_slices U hn M N β t g B hB a ha C hpatch
  dsimp only at hrange
  constructor
  · intro i J hi hlen
    have hm : projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) ∈
        Set.range (fun i : SosStackCoverActualPieceIndex a.history.lower C =>
          projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i)) :=
      ⟨i, congrArg (projectedPieceTiles n Θ₁ Θ₂) hi⟩
    rw [hrange] at hm
    obtain ⟨j, hj⟩ := hm
    have hcard : historyLength β ≤ ((projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J)).card : ℝ) := by
      rw [sosSmallLocality_projectedRow_card J (sosStackCoverActualPieceRow_injective _ _ i J hi)]
      exact hlen
    rw [← hj] at hcard
    have hret := (sosSmallLocality_retained_iff_projectedCard _ _ hL
      (fun j K hk => sosStackCoverActualPieceRow_injective _ _ j K hk) j).2 hcard
    obtain ⟨K, hk, hK⟩ := (mem_retainedRows_iff_exists _ _ j).1 hret
    exact ⟨j, K, hk, hK, hj.symm.trans (congrArg (projectedPieceTiles n Θ₁ Θ₂) hk)⟩
  · intro j K hj hlen
    have hm : projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K) ∈
        Set.range (fun j => projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces _ _ j)) :=
      ⟨j, congrArg (projectedPieceTiles n Θ₁ Θ₂) hj⟩
    rw [← hrange] at hm
    obtain ⟨i, hi⟩ := hm
    have hcard : historyLength β ≤ ((projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K)).card : ℝ) := by
      rw [sosSmallLocality_projectedRow_card K (sosStackCoverActualPieceRow_injective _ _ j K hj)]
      exact hlen
    rw [← hi] at hcard
    have hret := (sosSmallLocality_retained_iff_projectedCard _ _ hL
      (fun i J hk => sosStackCoverActualPieceRow_injective _ _ i J hk) i).2 hcard
    obtain ⟨J, hJ, hlenJ⟩ := (mem_retainedRows_iff_exists _ _ i).1 hret
    exact ⟨i, J, hJ, hlenJ, (congrArg (projectedPieceTiles n Θ₁ Θ₂) hJ).symm.trans hi⟩

/-- The lower-cover rows themselves match after assembling the transported history. -/
theorem interfaceMarkedGas_actualLowerPieces_assembled_retainedRows
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hL : 1 < historyLength β) :
    let hN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch
    let H := interfaceComponentsTransportLowerHistory a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN
    let D := interfaceComponentsTransportLowerComponentEquiv a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN C
    (∀ J, Sum.inr J ∈ lowerPieces a.history.lower C → historyLength β ≤ (J.length : ℝ) →
      ∃ K, Sum.inr K ∈ lowerPieces H D ∧ historyLength β ≤ (K.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K)) ∧
    (∀ K, Sum.inr K ∈ lowerPieces H D → historyLength β ≤ (K.length : ℝ) →
      ∃ J, Sum.inr J ∈ lowerPieces a.history.lower C ∧ historyLength β ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K)) := by
  dsimp only
  have h := interfaceMarkedGas_actualLower_assembled_retainedRows U hn M N β t g B hB a ha C hpatch hL
  dsimp only at h
  constructor
  · intro J hJ hlen
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hJ
    obtain ⟨j, K, hj, hK, heq⟩ := h.1 i J hi hlen
    exact ⟨K, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩, hK, heq⟩
  · intro K hK hlen
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hK
    obtain ⟨i, J, hi, hJ, heq⟩ := h.2 j K hj hlen
    exact ⟨J, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩, hJ, heq⟩

/-- Retained rows in an actual atom cover match those of its transported atom. -/
theorem interfaceMarkedGas_actualAtomPieces_transport_retainedRows
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hL : 1 < historyLength β) :
    let hN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch
    let a' := interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN
    (∀ J, Sum.inr J ∈ atomPieces a → historyLength β ≤ (J.length : ℝ) →
      ∃ K, Sum.inr K ∈ atomPieces a' ∧ historyLength β ≤ (K.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K)) ∧
    (∀ K, Sum.inr K ∈ atomPieces a' → historyLength β ≤ (K.length : ℝ) →
      ∃ J, Sum.inr J ∈ atomPieces a ∧ historyLength β ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K)) := by
  dsimp only
  let hN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch
  let a' := interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN
  let e := interfaceComponentsTransportLowerComponentEquiv a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN
  constructor
  · intro J hJ hlen
    rcases (mem_atomPieces_iff a _).1 hJ with ⟨C, hC⟩ | ⟨d, hd, hD⟩
    · obtain ⟨K, hK, hlenK, heq⟩ := (interfaceMarkedGas_actualLowerPieces_assembled_retainedRows
        U hn M N β t g B hB a ha C hpatch hL).1 J hC hlen
      exact ⟨K, (mem_atomPieces_iff a' _).2 (Or.inl ⟨e C, hK⟩), hlenK, heq⟩
    · let d' := interfaceComponentsTransportVerticalDefect a (sosPhysicalImageReference_monotone N)
        (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN ⟨d, hd⟩
      have hd' : d' ∈ a'.history.verticalDefects := by
        change d' ∈ interfaceComponentsTransportVerticalFamily a _ _ _ _
        exact Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_univ _, rfl⟩
      have hcover := interfaceMarkedGas_actualVertical_transport_cover U hn M N β t g B hB a ha hpatch ⟨d, hd⟩
      exact ⟨J, (mem_atomPieces_iff a' _).2 (Or.inr ⟨d', hd', hcover ▸ hD⟩), hlen, rfl⟩
  · intro K hK hlen
    rcases (mem_atomPieces_iff a' _).1 hK with ⟨D, hD⟩ | ⟨d', hd', hD⟩
    · let C := e.symm D
      have he : e C = D := e.apply_symm_apply D
      obtain ⟨J, hJ, hlenJ, heq⟩ := (interfaceMarkedGas_actualLowerPieces_assembled_retainedRows
        U hn M N β t g B hB a ha C hpatch hL).2 K (he ▸ hD) hlen
      exact ⟨J, (mem_atomPieces_iff a _).2 (Or.inl ⟨C, hJ⟩), hlenJ, heq⟩
    · change d' ∈ interfaceComponentsTransportVerticalFamily a _ _ _ _ at hd'
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hd'
      have hcover := interfaceMarkedGas_actualVertical_transport_cover U hn M N β t g B hB a ha hpatch d
      exact ⟨K, (mem_atomPieces_iff a _).2 (Or.inr ⟨d.val, d.property, hcover.symm ▸ hD⟩), hlen, rfl⟩

/-- Retained family-cover rows match for the actual atomwise transported family. -/
theorem interfaceMarkedGas_actualFamilyPieces_transport_retainedRows
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hL : 1 < historyLength β) :
    let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a.val a.property hpatch)
    let D := B.1.attach.image f
    (∀ J, Sum.inr J ∈ familyPieces B.1 → historyLength β ≤ (J.length : ℝ) →
      ∃ K, Sum.inr K ∈ familyPieces D ∧ historyLength β ≤ (K.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K)) ∧
    (∀ K, Sum.inr K ∈ familyPieces D → historyLength β ≤ (K.length : ℝ) →
      ∃ J, Sum.inr J ∈ familyPieces B.1 ∧ historyLength β ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K)) := by
  dsimp only
  let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a.val a.property hpatch)
  let D := B.1.attach.image f
  constructor
  · intro J hJ hlen
    obtain ⟨a, ha, hJa⟩ := (familyPieces_row_mem_iff B.1 J).1 hJ
    obtain ⟨K, hK, hlenK, heq⟩ := (interfaceMarkedGas_actualAtomPieces_transport_retainedRows
      U hn M N β t g B hB a ha hpatch hL).1 J hJa hlen
    exact ⟨K, (familyPieces_row_mem_iff D K).2
      ⟨f ⟨a, ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, hK⟩, hlenK, heq⟩
  · intro K hK hlen
    obtain ⟨a', ha', hKa⟩ := (familyPieces_row_mem_iff D K).1 hK
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨J, hJ, hlenJ, heq⟩ := (interfaceMarkedGas_actualAtomPieces_transport_retainedRows
      U hn M N β t g B hB a.val a.property hpatch hL).2 K hKa hlen
    exact ⟨J, (familyPieces_row_mem_iff B.1 J).2 ⟨a.val, a.property, hJ⟩, hlenJ, heq⟩

/-- The retained tubes of the atomwise transported family stay in the actual
common gas pattern. -/
theorem interfaceMarkedGas_actualTransportedFamily_retainedRows_commonPattern
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hL : 1 < historyLength β)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B.1 W) :
    let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a.val a.property hpatch)
    let D := B.1.attach.image f
    ∀ K, Sum.inr K ∈ familyPieces D → historyLength β ≤ (K.length : ℝ) →
      (K.tiles : Set _) ⊆ surfacePlaquetteImage (interfaceReferenceSurface N).1 ∧
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface N).1)
        K (historyRadius β) ⊆
        (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
          ((interfaceMarkedGasData U hn M β t).pattern g) : Set _) := by
  dsimp only
  intro K hK hlen
  let P := (interfaceMarkedGasData U hn M β t).pattern g
  let T := faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P
  let φ := physicalFootprintReference (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
  let ψ := physicalFootprintReference (interfaceReferenceSurface N) (sosPhysicalImageReference_monotone N)
  have hPM : P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) :=
    interfaceMarkedGas_pattern_subset_patch U hn M β t g
  have htiles := interfaceMarkedGas_commonPatch_tiles_eq M N P hPM hpatch
  have hTφ : (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin :=
    faceSetTiles_subset_tiling P
  have hTψ : (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin := by
    change (↑(faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P) : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ _
    rw [htiles]
    exact faceSetTiles_subset_tiling P
  have hKψ := (familyPieces_rows _ hK rfl).1
  obtain ⟨J, hJ, hlenJ, heq⟩ :=
    (interfaceMarkedGas_actualFamilyPieces_transport_retainedRows U hn M N β t g B hB hpatch hL).2 K hK hlen
  have hJrange : Sum.inr J ∈ Set.range (fun i : ↥(familyPieces B.1) => i.1) := ⟨⟨_, hJ⟩, rfl⟩
  have hsource := interfaceMarkedGas_actualRetainedRows_commonPattern U hn M β t g B hB W hW J hJrange hlenJ
  have hJP : projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) ⊆ T :=
    Finset.Subset.trans (interfaceMarkedGas_actualCover_piece U hn M β t g B hB ⟨_, hJ⟩).1
      (interfaceMarkedGas_actualCover_subset_pattern U hn M β t g B hB)
  have hJψ := interfaceRow_tiles_subset_other_of_commonPattern φ ψ T hTψ J hsource.1 hJP
  have htube := interfaceProjectedTube_eq_of_commonPattern_and_rowTiles φ ψ T hTφ hTψ J K
    (historyRadius β) hJψ hKψ heq hsource.2
  exact ⟨hKψ, htube ▸ hsource.2⟩

/-- The periodic enlargement agrees for the actual family and its atomwise
transport to a reference containing the gas pattern. -/
theorem interfaceMarkedGas_actualFamily_periodicEnlargement_eq
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hL : 1 < historyLength β)
    (W T : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B.1 W) :
    let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a.val a.property hpatch)
    let D := B.1.attach.image f
    periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface M).1)
      T (fun i : ↥(familyPieces B.1) => i.1) (historyLength β) (historyRadius β) =
    periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface N).1)
      T (fun i : ↥(familyPieces D) => i.1) (historyLength β) (historyRadius β) := by
  dsimp only
  let P := (interfaceMarkedGasData U hn M β t).pattern g
  let Q := faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P
  let φ := physicalFootprintReference (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
  let ψ := physicalFootprintReference (interfaceReferenceSurface N) (sosPhysicalImageReference_monotone N)
  have hPM := interfaceMarkedGas_pattern_subset_patch U hn M β t g
  have htiles := interfaceMarkedGas_commonPatch_tiles_eq M N P hPM hpatch
  have hQφ : (Q : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin :=
    faceSetTiles_subset_tiling P
  have hQψ : (Q : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin := by
    change (↑(faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) P) : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ _
    rw [htiles]
    exact faceSetTiles_subset_tiling P
  apply interfacePeriodicEnlargement_eq_of_commonPattern_rows φ ψ Q T hQφ hQψ _ _
    (historyLength β) (historyRadius β)
  · exact interfaceMarkedGas_actualRetainedRows_commonPattern U hn M β t g B hB W hW
  · rintro K ⟨i, hi⟩ hlen
    exact interfaceMarkedGas_actualTransportedFamily_retainedRows_commonPattern U hn M N β t g B hB hpatch hL W hW K (hi ▸ i.property) hlen
  · rintro J ⟨i, hi⟩ hlen
    have hJ : Sum.inr J ∈ familyPieces B.1 := hi ▸ i.property
    obtain ⟨K, hK, hlenK, heq⟩ :=
      (interfaceMarkedGas_actualFamilyPieces_transport_retainedRows U hn M N β t g B hB hpatch hL).1 J hJ hlen
    exact ⟨K, ⟨⟨_, hK⟩, rfl⟩, hlenK, heq,
      Finset.Subset.trans (interfaceMarkedGas_actualCover_piece U hn M β t g B hB ⟨_, hJ⟩).1
        (interfaceMarkedGas_actualCover_subset_pattern U hn M β t g B hB)⟩
  · rintro K ⟨i, hi⟩ hlen
    obtain ⟨J, hJ, hlenJ, heq⟩ :=
      (interfaceMarkedGas_actualFamilyPieces_transport_retainedRows U hn M N β t g B hB hpatch hL).2 K (hi ▸ i.property) hlen
    refine ⟨J, ⟨⟨_, hJ⟩, rfl⟩, hlenJ, heq, ?_⟩
    rw [← heq]
    exact Finset.Subset.trans (interfaceMarkedGas_actualCover_piece U hn M β t g B hB ⟨_, hJ⟩).1
      (interfaceMarkedGas_actualCover_subset_pattern U hn M β t g B hB)

/-- For the atomwise transport, equality of the expanded patterns and witness
existence suffices for equality of the actual witness enlargements. -/
theorem interfaceMarkedGas_actualWitness_enlargement_eq_of_pattern
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hL : 1 < historyLength β) :
    let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a.val a.property hpatch)
    let D := B.1.attach.image f
    interfaceExpandedComponentPattern M B.1 = interfaceExpandedComponentPattern N D →
    ((∃ W, InterfaceWitnessAt U β M B.1 W) ↔ ∃ W, InterfaceWitnessAt U β N D W) →
    interfaceWitnessEnlargement U β M B.1 = interfaceWitnessEnlargement U β N D := by
  dsimp only
  intro hpattern hexists
  by_cases h : ∃ W, InterfaceWitnessAt U β M B.1 W
  · obtain ⟨W, hW⟩ := h
    apply interfaceMarkedGas_actualWitness_enlargement_eq_of_construction U hn M N β t g B hB _ hpatch hpattern hexists
    have hPM : interfaceExpandedComponentPattern M B.1 ⊆
        interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) := by
      intro q hq
      exact interfaceMarkedGas_pattern_subset_patch U hn M β t g (by
        simp only [GasData.pattern, Finset.mem_biUnion]
        exact ⟨Sum.inl B, hB, interfaceWitnessEnlargement_cover U β M B.1 hq⟩)
    have hPN : interfaceExpandedComponentPattern M B.1 ⊆
        interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) := by
      intro q hq
      apply hpatch
      simp only [GasData.pattern, Finset.mem_biUnion]
      exact ⟨Sum.inl B, hB, interfaceWitnessEnlargement_cover U β M B.1 hq⟩
    have htiles := interfaceMarkedGas_commonPatch_tiles_eq M N
      (interfaceExpandedComponentPattern M B.1) hPM hPN
    rw [faceSetTiles_familyPattern, hpattern, faceSetTiles_familyPattern] at htiles
    rw [← htiles]
    exact interfaceMarkedGas_actualFamily_periodicEnlargement_eq U hn M N β t g B hB hpatch hL W (familyTiles B.1) hW
  · have hN := fun hN => h (hexists.mpr hN)
    unfold interfaceWitnessEnlargement
    rw [dif_neg h, dif_neg hN]
    exact hpattern

/-- Atomwise transport of an actual gas component preserves its allocated energy. -/
theorem interfaceMarkedGas_actualAtom_transport_energy
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    interfaceProposedGroupEnergy
      (interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
        (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
        (interfaceMarkedGas_actualAtom_footprint_subset_reference
          U hn M N β t g B hB a ha hpatch)) = interfaceProposedGroupEnergy a := by
  exact interfaceComponentsTransportGroup_energy a (sosPhysicalImageReference_monotone N)
    (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
    (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)

/-- Atomwise transport is injective on the actual component family. -/
theorem interfaceMarkedGas_actualAtom_transport_injective
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    Function.Injective (fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a.val a.property hpatch)) := by
  intro a b hab
  have hp : interfaceProposedGroupFootprint a.val = interfaceProposedGroupFootprint b.val := by
    have h := congrArg interfaceProposedGroupFootprint hab
    simpa only [interfaceComponentsTransportGroup_footprint] using h
  apply Subtype.ext
  let P := interfaceProposedGroupFootprint a.val
  have haN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a.val a.property hpatch
  have hbN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB b.val b.property hpatch
  have haM : P ⊆ orientedReferenceFaces (interfaceReferenceSurface M).1 :=
    interfaceProposedGroupFootprint_subset a.val
  have hbP : interfaceProposedGroupFootprint b.val ⊆ P := by simpa [P, hp]
  have hab' : interfaceComponentsTransportGroup a.val (sosPhysicalImageReference_monotone N)
      P (Set.Subset.refl _) haN = interfaceComponentsTransportGroup b.val
      (sosPhysicalImageReference_monotone N) P hbP haN := by
    simpa only [P, hp] using hab
  let e := interfaceComponentsLocalGroupEquiv (hφ := sosPhysicalImageReference_monotone M)
    P (sosPhysicalImageReference_monotone N) haM haN
  have he : e ⟨a.val, Set.Subset.refl _⟩ = e ⟨b.val, hbP⟩ := Subtype.ext hab'
  exact congrArg (fun x : InterfaceLocalGroupCarrier (φ := interfaceReferenceSurface M)
    (hφ := sosPhysicalImageReference_monotone M) P => x.val) (e.injective he)

/-- The actual family transport preserves its total allocated excess. -/
theorem interfaceMarkedGas_actualFamily_transport_excess
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a.val a.property hpatch)
    interfaceExpandedComponentExcess N (B.1.attach.image f) =
      interfaceExpandedComponentExcess M B.1 := by
  dsimp only
  unfold interfaceExpandedComponentExcess
  rw [Finset.sum_image (interfaceMarkedGas_actualAtom_transport_injective U hn M N β t g B hB hpatch).injOn]
  calc
    _ = ∑ a ∈ B.1.attach, interfaceProposedGroupEnergy a.val := by
      apply Finset.sum_congr rfl
      intro a ha
      exact interfaceMarkedGas_actualAtom_transport_energy U hn M N β t g B hB a.val a.property hpatch
    _ = _ := Finset.sum_attach B.1 interfaceProposedGroupEnergy

/-- At an actual gas component, compatibility and connectedness discharge the
geometric hypotheses of the witness-existence criterion. -/
theorem interfaceMarkedGas_actualWitness_exists_iff_lowCost :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (B : InterfaceGasComp M), Sum.inl B ∈ g.support →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ((∃ W, InterfaceWitnessAt U β M B.1 W) ↔ InterfaceExpandedComponentLowCost β M B.1) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceWitnessAt_exists_iff_lowCost
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M t g B hB hsys
  have hmem : B.1 ∈ interfacePerturbedExpandedComponents B.1 := by
    rw [B.2.2.2]
    exact Finset.mem_singleton_self _
  have hconn := interfaceExpandedComponentPattern_footprint_connected B.1 hmem
  rw [interfaceFaceFootprint_coe] at hconn
  exact hβ₀ U β hβ M B.1 B.2.2.1 hconn hsys

/-- Atomwise transport preserves compatibility of the actual component family. -/
theorem interfaceMarkedGas_actualFamily_transport_compatible
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a.val a.property hpatch)
    InterfaceAtomsCompatible (B.1.attach.image f) := by
  dsimp only
  intro x hx y hy hxy
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
  have hab : a.val ≠ b.val := by
    intro h
    apply hxy
    have : a = b := Subtype.ext h
    subst b
    rfl
  have hdis := B.2.2.1 a.val a.property b.val b.property hab
  simpa only [interfaceBudgetComponentProjectedFootprint,
    interfaceComponentsTransportGroup_footprint] using hdis

/-- The union of the actual atoms' old footprints is invariant under the
atomwise change of reference. -/
theorem interfaceMarkedGas_actualFamily_transport_oldFootprint
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a.val a.property hpatch)
    (⋃ a ∈ B.1.attach.image f, interfaceProposedGroupFootprint a) =
      ⋃ a ∈ B.1, interfaceProposedGroupFootprint a := by
  dsimp only
  ext q
  simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hq⟩
    exact ⟨a.val, a.property, by simpa only [interfaceComponentsTransportGroup_footprint] using hq⟩
  · rintro ⟨a, ha, hq⟩
    exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, by simpa only [interfaceComponentsTransportGroup_footprint] using hq⟩

/-- In the witness regime, equality of the actual expanded patterns alone
    suffices to transport the enlargement. -/
theorem interfaceMarkedGas_actualWitness_enlargement_eq_of_expandedPattern :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        1 < historyLength β →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
          (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
          (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
            U hn M N β t g B hB a.val a.property hpatch)
        let D := B.1.attach.image f
        interfaceExpandedComponentPattern M B.1 = interfaceExpandedComponentPattern N D →
        interfaceWitnessEnlargement U β M B.1 = interfaceWitnessEnlargement U β N D := by
  obtain ⟨β₀, hβ₀⟩ := interfaceWitnessAt_exists_iff_lowCost
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g B hB hpatch hL hsys
  dsimp only
  intro hpattern
  apply interfaceMarkedGas_actualWitness_enlargement_eq_of_pattern U hn M N β t g B hB hpatch hL hpattern
  have hmem : B.1 ∈ interfacePerturbedExpandedComponents B.1 := by
    rw [B.2.2.2]
    exact Finset.mem_singleton_self _
  have hconn := interfaceExpandedComponentPattern_footprint_connected B.1 hmem
  rw [interfaceFaceFootprint_coe] at hconn
  change ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
    ((interfaceExpandedComponentPattern M B.1 : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
      Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected at hconn
  have hconnN := hconn
  rw [hpattern] at hconnN
  have hM := hβ₀ U β hβ M B.1 B.2.2.1 hconn hsys
  have hN := hβ₀ U β hβ N _
    (interfaceMarkedGas_actualFamily_transport_compatible U hn M N β t g B hB hpatch)
    hconnN hsys
  rw [hM, hN]
  unfold InterfaceExpandedComponentLowCost
  rw [hpattern, interfaceMarkedGas_actualFamily_transport_excess U hn M N β t g B hB hpatch]

/-- At sufficiently large temperature the source scales supply the long-row
condition for actual witness-enlargement transport. -/
theorem interfaceMarkedGas_actualWitness_enlargement_eq_of_expandedPattern_large :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
          (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
          (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
            U hn M N β t g B hB a.val a.property hpatch)
        let D := B.1.attach.image f
        interfaceExpandedComponentPattern M B.1 = interfaceExpandedComponentPattern N D →
        interfaceWitnessEnlargement U β M B.1 = interfaceWitnessEnlargement U β N D := by
  obtain ⟨b, hb⟩ := interfaceMarkedGas_actualWitness_enlargement_eq_of_expandedPattern
  obtain ⟨b', hb'⟩ := Filter.eventually_atTop.mp (historyScales 1 (by norm_num))
  refine ⟨max b b', ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g B hB hpatch hsys
  have hs := hb' β (le_trans (le_max_right _ _) hβ)
  have hL : 1 < historyLength β := by
    have hr := hs.2.2.2.2.2.1
    have hl := hs.2.2.2.2.2.2.1
    nlinarith [sq_nonneg (historyRadius β - 2)]
  exact hb U β (le_trans (le_max_left _ _) hβ) hn M N t g B hB hpatch hL hsys

/-- Every face of an actual atom's expanded footprint belongs to the comparison
reference when the gas pattern is contained in its reference patch. -/
theorem interfaceMarkedGas_actualExpandedFootprint_subset_reference
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    interfaceExpandedFootprint a.history a.component ⊆
      orientedReferenceFaces (interfaceReferenceSurface N).1 := by
  intro q hq
  have hqa : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
      interfacePerturbedExpandedPattern a := by
    change _ ∈ (Set.Finite.toFinset _)
    rw [Set.Finite.mem_toFinset]
    exact ⟨q, hq, rfl⟩
  have hqg : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
      (interfaceMarkedGasData U hn M β t).pattern g := by
    simp only [GasData.pattern, Finset.mem_biUnion]
    exact ⟨Sum.inl B, hB, interfaceWitnessEnlargement_cover U β M B.1
      (Finset.mem_biUnion.mpr ⟨a, ha, hqa⟩)⟩
  have hqN := hpatch hqg
  rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at hqN
  exact (mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ (interfaceReferenceSurface N).2.choose
    (interfaceReferenceSurface N).1 (interfaceReferenceSurface N).2.choose_spec q).mp hqN

/-- The actual atom's input triangles have the same quotient tiling closure on
both references. This uses the common gas pattern and uniqueness of the
reference face incident to a triangle. -/
theorem interfaceMarkedGas_actualExpandedClosure_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let S := interfaceExpandedFootprintInput a.history a.component
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        interfaceReferenceTilingClosure (interfaceReferenceSurface M).1 S =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        interfaceReferenceTilingClosure (interfaceReferenceSurface N).1 S := by
  dsimp only
  let S := interfaceExpandedFootprintInput a.history a.component
  have hclosure : interfaceReferenceTilingClosure (interfaceReferenceSurface M).1 S =
      interfaceExpandedFootprint a.history a.component := rfl
  have hN := interfaceMarkedGas_actualExpandedFootprint_subset_reference
    U hn M N β t g B hB a ha hpatch
  apply Set.Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨hN (hclosure ▸ hq), hq.2⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨v, hvq, hvS⟩ := hq.2
    have hv := interfaceReferenceTilingClosure_covers
      (sosPhysicalImageReference_monotone M) S hvS
    obtain ⟨r, hr, hvr⟩ := hv
    have hvr' : v ∈ projectedPlaquetteTriangles r.1 := by
      simpa [projectedPlaquetteTriangles] using hvr
    have heq := referenceFaceOrbit_eq_of_triangleOrbit (interfaceReferenceSurface N)
      (sosPhysicalImageReference_monotone N) q r hq.1 (hN (hclosure ▸ hr))
      v v hvq hvr' rfl
    exact ⟨r, hr, heq.symm⟩

end
end TiltedIsing.Impl.Interface
