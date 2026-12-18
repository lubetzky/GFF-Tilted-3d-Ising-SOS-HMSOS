-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasDiagonalSlices
public import TiltedIsing.Impl.Sos.SosDiagonalTranslationAction
public import TiltedIsing.Impl.Sos.SosMixedEnvelopesTranslationEquiv
public import TiltedIsing.Impl.Sos.SosMixedEnvelopesTranslationLocality

/-! # Diagonal translation of complete interface histories -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- Translate all three stages of a complete history by the same diagonal
vector, including the admissible interface and the third-stage defects. -/
def interfaceMarkedGasDiagonalHistory {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (K : ℤ) (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    CompleteInterfaceHistory n Θ₁ Θ₂ (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ) where
  lower := sosMixedTranslateHistory K X.lower
  verticalDefects := sosMixedTranslateAxisDefectFamily K X.verticalDefects
  verticalNonempty := sosMixedTranslateAxisDefectFamily_supportsNonempty K _ X.verticalNonempty
  verticalSeparated := sosMixedTranslateAxisDefectFamily_separated K _ X.verticalSeparated
  interface := sosMixedLiftTranslateConfiguration K X.interface
  interfaceAdmissible := by
    obtain ⟨M, hM, hNB⟩ := X.interfaceAdmissible
    exact ⟨_, sosMixedLiftTranslate_mem_tiltedConfigs n Θ₁ Θ₂ M ⟨X.interface, hM⟩ K,
      sosMixedLiftTranslate_bubbleFree n Θ₁ Θ₂ M K X.interface hM hNB⟩
  interfaceIsPatch := by
    rw [X.interfaceIsPatch]
    exact sosMixedTranslateCombineAxisDefectFamily K X.verticalDefects X.verticalSeparated
  verticalTetris := by
    obtain ⟨M, hM, _⟩ := X.interfaceAdmissible
    rw [sosMixedLiftTranslate_tetris K X.interface
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M X.interface hM 2), X.verticalTetris]
    rfl

/-- The translation of an actual gas atom's complete history uses exactly
the translated third-stage defect family. -/
theorem interfaceMarkedGas_actualDiagonalHistory_verticalDefects
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    (interfaceMarkedGasDiagonalHistory K a.history).verticalDefects =
      sosMixedTranslateAxisDefectFamily K a.history.verticalDefects := rfl

/-- The actual vertical defects are reindexed bijectively by diagonal translation. -/
def interfaceMarkedGas_actualDiagonalVerticalEquiv
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    ↥a.history.verticalDefects ≃ ↥(interfaceMarkedGasDiagonalHistory K a.history).verticalDefects :=
  Equiv.ofBijective
    (fun d => ⟨sosMixedTranslateAxisDefect K d.1, Finset.mem_map.mpr ⟨d.1, d.2, rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (sosMixedTranslateAxisDefect_injective K (congrArg Subtype.val h)),
      fun d => by
        obtain ⟨x, hx, he⟩ := Finset.mem_map.mp d.2
        exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩

/-- The lower overlap components of an actual history are reindexed by the
diagonal translation of the complete history. -/
def interfaceMarkedGas_actualDiagonalLowerComponentEquiv
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    (historyOverlapGraph a.history.lower).ConnectedComponent ≃
      (historyOverlapGraph (interfaceMarkedGasDiagonalHistory K a.history).lower).ConnectedComponent :=
  sosMixedTranslateHistoryComponentEquiv K a.history.lower

/-- The two kinds of base objects of an actual complete history are reindexed
together by diagonal translation. -/
def interfaceMarkedGas_actualDiagonalBaseObjectEquiv
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    InterfaceBaseObject a.history.lower a.history.verticalDefects ≃
      InterfaceBaseObject (interfaceMarkedGasDiagonalHistory K a.history).lower
        (interfaceMarkedGasDiagonalHistory K a.history).verticalDefects :=
  Equiv.sumCongr (interfaceMarkedGas_actualDiagonalLowerComponentEquiv M a K)
    (interfaceMarkedGas_actualDiagonalVerticalEquiv M a K)

/-- The assigned footprint of each actual base object translates with it. -/
theorem interfaceMarkedGas_actualDiagonalBaseFootprint
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ)
    (d : InterfaceBaseObject a.history.lower a.history.verticalDefects) :
    sosMixedTranslateOrientedFace K ''
      interfaceBaseAssignedFootprint a.history.lower a.history.verticalDefects d =
    interfaceBaseAssignedFootprint (interfaceMarkedGasDiagonalHistory K a.history).lower
      (interfaceMarkedGasDiagonalHistory K a.history).verticalDefects
      (interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K d) := by
  cases d with
  | inl C =>
    exact sosMixedTranslateHistoryFootprint_eq K a.history.lower C
  | inr v =>
    change sosMixedTranslateOrientedFace K ''
      axisReferenceFootprint 2 (interfaceReferenceSurface M).1
        (nbhd2 (axisSupportLift 2 v.val.support)) =
      axisReferenceFootprint 2 (sosMixedLiftTranslateReference K (interfaceReferenceSurface M)).1
        (nbhd2 (axisSupportLift 2 (sosMixedTranslateAxisDefect K v.val).support))
    rw [sosMixedTranslateAxisReferenceFootprint]
    congr 1
    change sosMixedPlaneSupportTranslate 2 K (nbhd2 (axisSupportLift 2 v.val.support)) =
      nbhd2 (axisSupportLift 2 (sosMixedAxisSupportTranslate 2 K v.val.support))
    rw [axisSupportLift_translate, sosMixedTranslateNbhd2]

/-- Diagonal translation preserves the overlap graph of the actual base objects. -/
def interfaceMarkedGas_actualDiagonalBaseGraphIso
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    interfaceBaseOverlapGraph a.history.lower a.history.verticalDefects ≃g
      interfaceBaseOverlapGraph (interfaceMarkedGasDiagonalHistory K a.history).lower
        (interfaceMarkedGasDiagonalHistory K a.history).verticalDefects where
  toEquiv := interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K
  map_rel_iff' := by
    intro x y
    change (interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K x ≠
      interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K y ∧
      (interfaceBaseAssignedFootprint _ _ (interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K x) ∩
       interfaceBaseAssignedFootprint _ _ (interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K y)).Nonempty) ↔
      (x ≠ y ∧ (interfaceBaseAssignedFootprint _ _ x ∩ interfaceBaseAssignedFootprint _ _ y).Nonempty)
    rw [← interfaceMarkedGas_actualDiagonalBaseFootprint M a K x,
      ← interfaceMarkedGas_actualDiagonalBaseFootprint M a K y]
    refine and_congr (interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K).injective.ne_iff ?_
    constructor
    · rintro ⟨z, ⟨p, hp, hpz⟩, q, hq, hqz⟩
      have hpq : p = q := (sosMixedTranslateOrientedFaceEquiv K).injective (hpz.trans hqz.symm)
      exact ⟨p, hp, hpq ▸ hq⟩
    · rintro ⟨z, hz, hz'⟩
      exact ⟨sosMixedTranslateOrientedFace K z, ⟨z, hz, rfl⟩, z, hz', rfl⟩

/-- Diagonal translation reindexes the actual base overlap components. -/
def interfaceMarkedGas_actualDiagonalBaseComponentEquiv
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    (interfaceBaseOverlapGraph a.history.lower a.history.verticalDefects).ConnectedComponent ≃
      (interfaceBaseOverlapGraph (interfaceMarkedGasDiagonalHistory K a.history).lower
        (interfaceMarkedGasDiagonalHistory K a.history).verticalDefects).ConnectedComponent :=
  (interfaceMarkedGas_actualDiagonalBaseGraphIso M a K).connectedComponentEquiv

/-- The diagonal translate of an actual atom is an atom of the translated reference. -/
def interfaceMarkedGas_actualDiagonalAtom
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    @InterfaceProposedGroupHistory n Θ₁ Θ₂
      (sosMixedLiftTranslateReference K (interfaceReferenceSurface M))
      (sosMixedLiftTranslate_monotone K (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)) where
  history := interfaceMarkedGasDiagonalHistory K a.history
  component := interfaceMarkedGas_actualDiagonalBaseComponentEquiv M a K a.component
  everyMemberBelongs := by
    intro d'
    let e := interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K
    let iso := interfaceMarkedGas_actualDiagonalBaseGraphIso M a K
    obtain ⟨d, rfl⟩ := e.surjective d'
    change (interfaceBaseOverlapGraph _ _).connectedComponentMk (iso.toEquiv d) =
      iso.connectedComponentEquiv a.component
    exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
      (φ := iso) (C := a.component) (v := d)).2 (a.everyMemberBelongs d)

/-- The complete footprint of an actual atom translates with its base objects. -/
theorem interfaceMarkedGas_actualDiagonalAtom_footprint
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    sosMixedTranslateOrientedFace K '' interfaceProposedGroupFootprint a =
      interfaceProposedGroupFootprint (interfaceMarkedGas_actualDiagonalAtom M a K) := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨d, hd, hr⟩ := Set.mem_iUnion₂.mp hr
    apply Set.mem_iUnion₂.mpr
    refine ⟨interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K d,
      (interfaceMarkedGas_actualDiagonalAtom M a K).everyMemberBelongs _, ?_⟩
    change sosMixedTranslateOrientedFace K r ∈ interfaceBaseAssignedFootprint
      (interfaceMarkedGasDiagonalHistory K a.history).lower
      (interfaceMarkedGasDiagonalHistory K a.history).verticalDefects
      (interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K d)
    rw [← interfaceMarkedGas_actualDiagonalBaseFootprint M a K d]
    exact ⟨r, hr, rfl⟩
  · intro hq
    obtain ⟨d', hd', hq⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨d, rfl⟩ := (interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K).surjective d'
    change q ∈ interfaceBaseAssignedFootprint (interfaceMarkedGasDiagonalHistory K a.history).lower
      (interfaceMarkedGasDiagonalHistory K a.history).verticalDefects
      (interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K d) at hq
    rw [← interfaceMarkedGas_actualDiagonalBaseFootprint M a K d] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    exact ⟨r, Set.mem_iUnion₂.mpr ⟨d, a.everyMemberBelongs d, hr⟩, rfl⟩

/-- The periodic tiles of an atom's base footprint, before enlargement. -/
def interfaceMarkedGasBaseTiles {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) : Set (PeriodicTile n Θ₁ Θ₂) :=
  {p | ∃ q, ∃ hq : q ∈ interfaceProposedGroupFootprint a,
    sosMixedOrientedFacePeriodicTile φ hφ q (interfaceProposedGroupFootprint_subset a hq) = p}

/-- Diagonal transport preserves the periodic tiles of the actual base footprint. -/
theorem interfaceMarkedGas_actualDiagonalAtom_baseTiles
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    interfaceMarkedGasBaseTiles (interfaceMarkedGas_actualDiagonalAtom M a K) =
      interfaceMarkedGasBaseTiles a := by
  ext p
  simp only [interfaceMarkedGasBaseTiles, Set.mem_setOf_eq]
  constructor
  · rintro ⟨q', hq', hp⟩
    have him : q' ∈ sosMixedTranslateOrientedFace K '' interfaceProposedGroupFootprint a := by
      rw [interfaceMarkedGas_actualDiagonalAtom_footprint]
      exact hq'
    obtain ⟨q, hq, rfl⟩ := him
    refine ⟨q, hq, ?_⟩
    exact (sosMixedTranslateOrientedFace_periodicTile_eq K (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) q (interfaceProposedGroupFootprint_subset a hq)
      (interfaceProposedGroupFootprint_subset _ hq')).trans hp
  · rintro ⟨q, hq, hp⟩
    have hq' : sosMixedTranslateOrientedFace K q ∈
        interfaceProposedGroupFootprint (interfaceMarkedGas_actualDiagonalAtom M a K) := by
      rw [← interfaceMarkedGas_actualDiagonalAtom_footprint]
      exact ⟨q, hq, rfl⟩
    refine ⟨sosMixedTranslateOrientedFace K q, hq', ?_⟩
    exact (sosMixedTranslateOrientedFace_periodicTile_eq K (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) q (interfaceProposedGroupFootprint_subset a hq)
      (interfaceProposedGroupFootprint_subset _ hq')).symm.trans hp

/-- Each vertical defect of an actual atom occurs in the translated complete
history, with precisely the shifted cover slots. -/
theorem interfaceMarkedGas_actualDiagonalHistory_verticalSlots
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (d : ↥a.history.verticalDefects) (K : ℤ) :
    ∃ d' ∈ (interfaceMarkedGasDiagonalHistory (-K) a.history).verticalDefects,
      axisDefectStackCoverSlots d' =
        (axisDefectStackCoverSlots d.val).image
          (fun x => x - (QuotientAddGroup.mk (K,K) : VSlot n Θ₁ Θ₂)) := by
  refine ⟨sosMixedTranslateAxisDefect (-K) d.val, ?_,
    interfaceMarkedGas_actualVertical_diagonal_slots M a d K⟩
  change sosMixedTranslateAxisDefect (-K) d.val ∈
    sosMixedTranslateAxisDefectFamily (-K) a.history.verticalDefects
  exact Finset.mem_map.mpr ⟨d.val, d.property, rfl⟩

/-- A retained row of an actual vertical defect is matched by a retained row
belonging to the translated complete history, with the same projected tiles. -/
theorem interfaceMarkedGas_actualDiagonalHistory_retainedRow
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (d : ↥a.history.verticalDefects) (K : ℤ)
    (L : ℝ) (J : StraightRow)
    (hJ : Sum.inr J ∈ thirdStagePieces (interfaceReferenceSurface M).1
      (axisDefectStackCoverSlots d.val)) (hL : L ≤ (J.length : ℝ)) :
    ∃ d' ∈ (interfaceMarkedGasDiagonalHistory (-K) a.history).verticalDefects,
      ∃ R, Sum.inr R ∈ thirdStagePieces
        (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
        (axisDefectStackCoverSlots d') ∧ L ≤ (R.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) := by
  obtain ⟨R, hR, hlen, heq⟩ :=
    interfaceMarkedGas_actualVertical_diagonal_retained_row M a d K L J hJ hL
  refine ⟨sosMixedTranslateAxisDefect (-K) d.val, ?_, R, hR, hlen, heq⟩
  change sosMixedTranslateAxisDefect (-K) d.val ∈
    sosMixedTranslateAxisDefectFamily (-K) a.history.verticalDefects
  exact Finset.mem_map.mpr ⟨d.val, d.property, rfl⟩

/-- Every retained row of a translated vertical defect has a matching row
in the original actual history. -/
theorem interfaceMarkedGas_actualDiagonalHistory_retainedRow_reverse
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) (L : ℝ)
    (d' : ↥(interfaceMarkedGasDiagonalHistory (-K) a.history).verticalDefects)
    (R : StraightRow)
    (hR : Sum.inr R ∈ thirdStagePieces
      (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
      (axisDefectStackCoverSlots d'.val)) (hL : L ≤ (R.length : ℝ)) :
    ∃ d ∈ a.history.verticalDefects, ∃ J,
      Sum.inr J ∈ thirdStagePieces (interfaceReferenceSurface M).1
        (axisDefectStackCoverSlots d) ∧ L ≤ (J.length : ℝ) ∧
      projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) := by
  have hd := d'.property
  change d'.val ∈ sosMixedTranslateAxisDefectFamily (-K) a.history.verticalDefects at hd
  obtain ⟨d, hd, heq⟩ := Finset.mem_map.mp hd
  change sosMixedTranslateAxisDefect (-K) d = d'.val at heq
  have hr : Sum.inr R ∈ thirdStagePieces
      (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
      (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect (-K) d)) := by
    rw [heq]
    exact hR
  obtain ⟨J, hJ, hlen, heqJ⟩ :=
    interfaceMarkedGas_actualVertical_diagonal_retained_row_reverse M a ⟨d, hd⟩ K L R hr hL
  exact ⟨d, hd, J, hJ, hlen, heqJ⟩

/-- Incidence slices in the actual complete lower history retain their projected
    tiles under diagonal translation, independently of the chosen piece lift. -/
theorem interfaceMarkedGas_actualDiagonalLower_slices
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex a.history.lower C) :
    projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i) =
      projectedPieceTiles n Θ₁ Θ₂
        (sosStackCoverComponentPeriodicPieces (interfaceMarkedGasDiagonalHistory K a.history).lower
          (interfaceMarkedGas_actualDiagonalLowerComponentEquiv M a K C)
          (sosMixedTranslateActualPieceIndexEquiv K a.history.lower C i)) := by
  change projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i) =
    projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces
      (sosMixedTranslateHistory K a.history.lower)
      (sosMixedTranslateHistoryComponentEquiv K a.history.lower C)
      (sosMixedTranslateActualPieceIndexEquiv K a.history.lower C i))
  have hc : sosStackCoverActualPieceCandidate
      (sosMixedTranslateActualPieceIndexEquiv K a.history.lower C i) =
      sosMixedTranslateHistoryPieceIndexEquiv K a.history.lower C
        (sosStackCoverActualPieceCandidate i) := by
    cases i <;> rfl
  have h := sosMixedTranslateOccurrencePeriodicTiles_eq K a.history.lower C
    (sosStackCoverActualPieceCandidate i)
  rw [← hc] at h
  simpa only [sosStackCoverComponentPeriodicPieces,
    sosStackCoverActualPieceRow_occurrence_eq] using h

/-- Retention of each actual lower incidence is preserved for every row
threshold above one. -/
theorem interfaceMarkedGas_actualDiagonalLower_retained
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (L : ℝ) (hL : 1 < L)
    (i : SosStackCoverActualPieceIndex a.history.lower C) :
    i ∈ retainedRows (sosStackCoverComponentPeriodicPieces a.history.lower C) L ↔
      sosMixedTranslateActualPieceIndexEquiv K a.history.lower C i ∈
        retainedRows (sosStackCoverComponentPeriodicPieces
          (interfaceMarkedGasDiagonalHistory K a.history).lower
          (interfaceMarkedGas_actualDiagonalLowerComponentEquiv M a K C)) L := by
  change i ∈ retainedRows (sosStackCoverComponentPeriodicPieces a.history.lower C) L ↔
    sosMixedTranslateActualPieceIndexEquiv K a.history.lower C i ∈
      retainedRows (sosStackCoverComponentPeriodicPieces
        (sosMixedTranslateHistory K a.history.lower)
        (sosMixedTranslateHistoryComponentEquiv K a.history.lower C)) L
  rw [sosSmallLocality_retained_iff_projectedCard
        (sosStackCoverComponentPeriodicPieces a.history.lower C) L hL
        (fun i J hi => sosStackCoverActualPieceRow_injective _ _ i J hi),
      sosSmallLocality_retained_iff_projectedCard
        (sosStackCoverComponentPeriodicPieces (sosMixedTranslateHistory K a.history.lower)
          (sosMixedTranslateHistoryComponentEquiv K a.history.lower C)) L hL
        (fun i J hi => sosStackCoverActualPieceRow_injective _ _ i J hi)]
  have he := interfaceMarkedGas_actualDiagonalLower_slices M a K C i
  change projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i) =
    projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces
      (sosMixedTranslateHistory K a.history.lower)
      (sosMixedTranslateHistoryComponentEquiv K a.history.lower C)
      (sosMixedTranslateActualPieceIndexEquiv K a.history.lower C i)) at he
  rw [he]

/-- Retained rows in the complete lower history match those in its diagonal
translate by projected tile set, in both directions. -/
theorem interfaceMarkedGas_actualDiagonalLower_rows
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (L : ℝ) (hL : 1 < L) :
    (∀ J, Sum.inr J ∈ lowerPieces a.history.lower C → L ≤ (J.length : ℝ) →
      ∃ R, Sum.inr R ∈ lowerPieces (interfaceMarkedGasDiagonalHistory K a.history).lower
          (interfaceMarkedGas_actualDiagonalLowerComponentEquiv M a K C) ∧
        L ≤ (R.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) ∧
    (∀ R, Sum.inr R ∈ lowerPieces (interfaceMarkedGasDiagonalHistory K a.history).lower
          (interfaceMarkedGas_actualDiagonalLowerComponentEquiv M a K C) → L ≤ (R.length : ℝ) →
      ∃ J, Sum.inr J ∈ lowerPieces a.history.lower C ∧ L ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) := by
  constructor
  · intro J hJ hlen
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hJ
    have hr := (interfaceMarkedGas_actualDiagonalLower_retained M a K C L hL i).1
      ((mem_retainedRows_iff_exists _ _ i).2 ⟨J, hi, hlen⟩)
    obtain ⟨R, hR, hlenR⟩ := (mem_retainedRows_iff_exists _ _ _).1 hr
    refine ⟨R, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hR⟩, hlenR, ?_⟩
    have he := interfaceMarkedGas_actualDiagonalLower_slices M a K C i
    rw [hi, hR] at he
    exact he
  · intro R hR hlen
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hR
    let e := sosMixedTranslateActualPieceIndexEquiv K a.history.lower C
    let i := e.symm j
    have hij : e i = j := e.apply_symm_apply j
    have hr' : e i ∈ retainedRows (sosStackCoverComponentPeriodicPieces
        (interfaceMarkedGasDiagonalHistory K a.history).lower
        (interfaceMarkedGas_actualDiagonalLowerComponentEquiv M a K C)) L := by
      rw [hij]
      exact (mem_retainedRows_iff_exists _ _ j).2 ⟨R, hj, hlen⟩
    have hr := (interfaceMarkedGas_actualDiagonalLower_retained M a K C L hL i).2 hr'
    obtain ⟨J, hJ, hlenJ⟩ := (mem_retainedRows_iff_exists _ _ i).1 hr
    refine ⟨J, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hJ⟩, hlenJ, ?_⟩
    have he := interfaceMarkedGas_actualDiagonalLower_slices M a K C i
    change projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i) =
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces
        (interfaceMarkedGasDiagonalHistory K a.history).lower
        (interfaceMarkedGas_actualDiagonalLowerComponentEquiv M a K C) (e i)) at he
    rw [hij, hJ, hj] at he
    exact he

/-- The actual atom family transported along a diagonal shift. -/
def interfaceMarkedGas_actualDiagonalFamily
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) :=
  B.image (fun a => interfaceMarkedGas_actualDiagonalAtom M a K)

/-- The union of base-footprint tiles of an actual family is preserved by
its diagonal translation. -/
theorem interfaceMarkedGas_actualDiagonalFamily_baseTiles
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) :
    (⋃ a ∈ interfaceMarkedGas_actualDiagonalFamily M B K, interfaceMarkedGasBaseTiles a) =
      ⋃ a ∈ B, interfaceMarkedGasBaseTiles a := by
  ext p
  simp only [Set.mem_iUnion, interfaceMarkedGas_actualDiagonalFamily, Finset.mem_image]
  constructor
  · rintro ⟨a', ⟨a, ha, rfl⟩, hp⟩
    exact ⟨a, ha, (interfaceMarkedGas_actualDiagonalAtom_baseTiles M a K) ▸ hp⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (interfaceMarkedGas_actualDiagonalAtom_baseTiles M a K).symm ▸ hp⟩

/-- Retained lower rows of actual atoms are represented in the cover of the
translated actual family. -/
theorem interfaceMarkedGas_actualDiagonalFamily_lowerRow
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (a : InterfaceAtomOf M) (ha : a ∈ B)
    (K : ℤ) (L : ℝ) (hL : 1 < L)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (J : StraightRow) (hJ : Sum.inr J ∈ lowerPieces a.history.lower C)
    (hlen : L ≤ (J.length : ℝ)) :
    ∃ R, Sum.inr R ∈ familyPieces (interfaceMarkedGas_actualDiagonalFamily M B K) ∧
      L ≤ (R.length : ℝ) ∧
      projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) := by
  obtain ⟨R, hR, hr, he⟩ :=
    (interfaceMarkedGas_actualDiagonalLower_rows M a K C L hL).1 J hJ hlen
  have ham : interfaceMarkedGas_actualDiagonalAtom M a K ∈
      interfaceMarkedGas_actualDiagonalFamily M B K := Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hm : Sum.inr R ∈ familyPieces (interfaceMarkedGas_actualDiagonalFamily M B K) :=
    (familyPieces_row_mem_iff_lower_or_vertical _ R).2 ⟨_, ham, Or.inl ⟨_, hR⟩⟩
  exact ⟨R, hm, hr, he⟩

/-- The two diagonal-shift conventions give the same reference spins. -/
theorem interfaceMarkedGas_diagonalReference_spin
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (K : ℤ) :
    (sosMixedLiftTranslateReference (-K) (interfaceReferenceSurface M)).1 =
      (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1 := by
  rw [sosMixedLiftTranslateReference_val]
  funext c
  simp only [sosMixedLiftTranslateConfiguration_apply, sosMixedLiftTranslation,
    sosLocalitySurfaceShift, sosLocalitySpinShift]
  have h : c - (-K,-K,-K) = c + (K,K,K) := by
    ext <;> simp [Prod.sub_def, Prod.add_def]
  rw [h]

/-- Retained vertical rows of actual atoms are represented in the translated
actual family cover. -/
theorem interfaceMarkedGas_actualDiagonalFamily_verticalRow
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (a : InterfaceAtomOf M) (ha : a ∈ B)
    (K : ℤ) (L : ℝ) (d : ↥a.history.verticalDefects) (J : StraightRow)
    (hJ : Sum.inr J ∈ thirdStagePieces (interfaceReferenceSurface M).1
      (axisDefectStackCoverSlots d.val)) (hlen : L ≤ (J.length : ℝ)) :
    ∃ R, Sum.inr R ∈ familyPieces (interfaceMarkedGas_actualDiagonalFamily M B (-K)) ∧
      L ≤ (R.length : ℝ) ∧
      projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) := by
  obtain ⟨d', hd', R, hR, hr, he⟩ :=
    interfaceMarkedGas_actualDiagonalHistory_retainedRow M a d K L J hJ hlen
  have hR' : Sum.inr R ∈ thirdStagePieces
      (sosMixedLiftTranslateReference (-K) (interfaceReferenceSurface M)).1
      (axisDefectStackCoverSlots d') := by
    rw [interfaceMarkedGas_diagonalReference_spin]
    exact hR
  have ham : interfaceMarkedGas_actualDiagonalAtom M a (-K) ∈
      interfaceMarkedGas_actualDiagonalFamily M B (-K) := Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hm : Sum.inr R ∈ familyPieces (interfaceMarkedGas_actualDiagonalFamily M B (-K)) :=
    (familyPieces_row_mem_iff_lower_or_vertical _ R).2 ⟨_, ham, Or.inr ⟨d', hd', hR'⟩⟩
  exact ⟨R, hm, hr, he⟩

/-- Every retained row of the actual family is matched in the cover of the
translated actual family. -/
theorem interfaceMarkedGas_actualDiagonalFamily_rows_forward
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) (L : ℝ) (hL : 1 < L)
    (J : StraightRow) (hJ : Sum.inr J ∈ familyPieces B) (hlen : L ≤ (J.length : ℝ)) :
    ∃ R, Sum.inr R ∈ familyPieces (interfaceMarkedGas_actualDiagonalFamily M B (-K)) ∧
      L ≤ (R.length : ℝ) ∧
      projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) := by
  obtain ⟨a, ha, h⟩ := (familyPieces_row_mem_iff_lower_or_vertical B J).1 hJ
  rcases h with ⟨C, hC⟩ | ⟨d, hd, hD⟩
  · exact interfaceMarkedGas_actualDiagonalFamily_lowerRow M B a ha (-K) L hL C J hC hlen
  · exact interfaceMarkedGas_actualDiagonalFamily_verticalRow M B a ha K L ⟨d, hd⟩ J hD hlen

/-- Every retained row in the translated actual family cover is matched in
the original family cover. -/
theorem interfaceMarkedGas_actualDiagonalFamily_rows_reverse
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) (L : ℝ) (hL : 1 < L)
    (R : StraightRow) (hR : Sum.inr R ∈ familyPieces (interfaceMarkedGas_actualDiagonalFamily M B (-K)))
    (hlen : L ≤ (R.length : ℝ)) :
    ∃ J, Sum.inr J ∈ familyPieces B ∧ L ≤ (J.length : ℝ) ∧
      projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) := by
  obtain ⟨a', ha', h⟩ := (familyPieces_row_mem_iff_lower_or_vertical _ R).1 hR
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  rcases h with ⟨C', hC⟩ | ⟨d', hd', hD⟩
  · let e := interfaceMarkedGas_actualDiagonalLowerComponentEquiv M a (-K)
    let C := e.symm C'
    have hc : e C = C' := e.apply_symm_apply C'
    have hC' : Sum.inr R ∈ lowerPieces (interfaceMarkedGasDiagonalHistory (-K) a.history).lower
        (e C) := by rw [hc]; exact hC
    obtain ⟨J, hJ, hj, he⟩ :=
      (interfaceMarkedGas_actualDiagonalLower_rows M a (-K) C L hL).2 R hC' hlen
    exact ⟨J, (familyPieces_row_mem_iff_lower_or_vertical B J).2
      ⟨a, ha, Or.inl ⟨C, hJ⟩⟩, hj, he⟩
  · have hD' : Sum.inr R ∈ thirdStagePieces
        (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
        (axisDefectStackCoverSlots d') := by
      rw [← interfaceMarkedGas_diagonalReference_spin M K]
      exact hD
    obtain ⟨d, hd, J, hJ, hj, he⟩ :=
      interfaceMarkedGas_actualDiagonalHistory_retainedRow_reverse M a K L ⟨d', hd'⟩ R hD' hlen
    exact ⟨J, (familyPieces_row_mem_iff_lower_or_vertical B J).2
      ⟨a, ha, Or.inr ⟨d, hd, hJ⟩⟩, hj, he⟩

/-- The enlargement is unchanged when the actual family cover is transported
diagonally, for an arbitrary common tile set. -/
theorem interfaceMarkedGas_actualDiagonalFamily_enlargement
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) (L R : ℝ) (hL : 1 < L)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface M).1)
      T (fun i : ↥(familyPieces B) => i.1) L R =
    periodicStackEnlargement n Θ₁ Θ₂
      (surfacePlaquetteImage (sosMixedLiftTranslateReference (-K) (interfaceReferenceSurface M)).1)
      T (fun i : ↥(familyPieces (interfaceMarkedGas_actualDiagonalFamily M B (-K))) => i.1) L R := by
  let φ := physicalFootprintReference (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
  have ht : surfacePlaquetteImage (sosMixedLiftTranslateReference (-K) (interfaceReferenceSurface M)).1 =
      surfacePlaquetteImage φ.spin := by
    rw [interfaceMarkedGas_diagonalReference_spin]
    exact sosLocalitySpinShift_surfaceImage_diagonal K (interfaceReferenceSurface M).1
  apply interfacePeriodicEnlargement_eq_of_rowObservables n Θ₁ Θ₂ _ _ T _ _ L R
  · rintro J ⟨i, hi⟩ hlen
    have hJ : Sum.inr J ∈ familyPieces B := hi ▸ i.property
    obtain ⟨Q, hQ, hq, heq⟩ :=
      interfaceMarkedGas_actualDiagonalFamily_rows_forward M B K L hL J hJ hlen
    have hsub := (familyPieces_rows (interfaceMarkedGas_actualDiagonalFamily M B (-K)) hQ rfl).1
    rw [ht] at hsub
    have he := sosSmallLocality_projectedTube_eq_of_tileImage_eq φ J Q R
      (familyPieces_rows B hJ rfl).1 hsub (by simpa only [projectedPieceTiles] using heq)
    exact ⟨Q, ⟨⟨_, hQ⟩, rfl⟩, hq, heq, by rw [ht]; exact he⟩
  · rintro Q ⟨i, hi⟩ hlen
    have hQ : Sum.inr Q ∈ familyPieces (interfaceMarkedGas_actualDiagonalFamily M B (-K)) := hi ▸ i.property
    obtain ⟨J, hJ, hj, heq⟩ :=
      interfaceMarkedGas_actualDiagonalFamily_rows_reverse M B K L hL Q hQ hlen
    have hsub := (familyPieces_rows (interfaceMarkedGas_actualDiagonalFamily M B (-K)) hQ rfl).1
    rw [ht] at hsub
    have he := sosSmallLocality_projectedTube_eq_of_tileImage_eq φ J Q R
      (familyPieces_rows B hJ rfl).1 hsub (by simpa only [projectedPieceTiles] using heq)
    exact ⟨J, ⟨⟨_, hJ⟩, rfl⟩, hj, heq, by rw [ht]; exact he⟩

/-- An actual witness is the enlargement of the transported actual family
cover, using the original family tiles. -/
theorem interfaceMarkedGas_actualDiagonalFamily_eq_witness
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β : ℝ)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) (hL : 1 < historyLength β)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B W) :
    (W : Set (PeriodicTile n Θ₁ Θ₂)) =
      periodicStackEnlargement n Θ₁ Θ₂
        (surfacePlaquetteImage (sosMixedLiftTranslateReference (-K) (interfaceReferenceSurface M)).1)
        (familyTiles B)
        (fun i : ↥(familyPieces (interfaceMarkedGas_actualDiagonalFamily M B (-K))) => i.1)
        (historyLength β) (historyRadius β) := by
  rw [hW.2.1.construction, interfaceMarkedGas_actualDiagonalFamily_enlargement M B K _ _ hL]

/-- The translated actual family cover of a witnessed gas component lies in
the actual gas pattern. -/
theorem interfaceMarkedGas_actualDiagonalFamily_subset_pattern
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support) (K : ℤ)
    (hL : 1 < historyLength β)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B.1 W) :
    periodicStackEnlargement n Θ₁ Θ₂
      (surfacePlaquetteImage (sosMixedLiftTranslateReference (-K) (interfaceReferenceSurface M)).1)
      (familyTiles B.1)
      (fun i : ↥(familyPieces (interfaceMarkedGas_actualDiagonalFamily M B.1 (-K))) => i.1)
      (historyLength β) (historyRadius β) ⊆
    (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
      ((interfaceMarkedGasData U hn M β t).pattern g) : Set _) := by
  intro x hx
  have hxW : x ∈ W := by
    change x ∈ (W : Set _)
    rw [interfaceMarkedGas_actualDiagonalFamily_eq_witness U M β B.1 K hL W hW]
    exact hx
  have hxE : x ∈ faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) (interfaceWitnessEnlargement U β M B.1) := by
    rwa [faceSetTiles_enlargement_of_witness M U β B.1 hW]
  apply faceSetTiles_mono _ hxE
  intro q hq
  simp only [GasData.pattern, Finset.mem_biUnion]
  exact ⟨Sum.inl B, hB, hq⟩

end
end TiltedIsing.Impl.Interface
