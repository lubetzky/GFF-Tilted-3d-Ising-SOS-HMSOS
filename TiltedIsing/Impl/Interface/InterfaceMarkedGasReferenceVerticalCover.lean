-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasReferenceSlices
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasCoverRows
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasDiagonalHistory
import TiltedIsing.Impl.Sos.SmallLocalityWitnessChoices

/-! # Third-stage cover under reference transport -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical

noncomputable section

/-- A third-stage cover piece is fixed by local reference transport on the
column window of its actual defect. -/
theorem interfaceVertical_piece_of_referenceTransport
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (hψ : IsMonotoneSurface ψ.1)
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace) (ha : interfaceProposedGroupFootprint a ⊆ P)
    (hP : P ⊆ orientedReferenceFaces ψ.1)
    (d : ↥a.history.verticalDefects) (i : VSlot n Θ₁ Θ₂ × Fin 3)
    (hi : ThirdValid (axisDefectStackCoverSlots d.val) i) :
    thirdPieceOf φ.1 i =
      thirdPieceOf ψ.1 i := by
  have hne := a.history.verticalNonempty d.val d.property
  have hcol (z : Square) (hz : z ∈ thirdSlotRegion (axisDefectStackCoverSlots d.val)) :
      ∀ k : ℤ, φ.1 (z.1, z.2, k) =
        ψ.1 (z.1, z.2, k) := by
    have hz' : z ∈ nbhd2 (axisSupportLift 2 d.val.support) := by
      rwa [nbhd2_axisSupportLift_eq_slotRegion d.val hne]
    have hq := interfaceBaseAssignedFootprint_columnFace
      a.history.lower a.history.verticalDefects d z hz'
    have hqP : columnReferenceFace φ.1 z ∈ P :=
      ha (interfaceProposedGroup_verticalFootprint_subset a d hq)
    exact interfaceComponents_referenceColumn_eq hφ
      hψ P hP z hqP
  have hh (z : Square) (hz : z ∈ thirdSlotRegion (axisDefectStackCoverSlots d.val)) :
      TiltedIsing.columnHeight φ.1 z =
        TiltedIsing.columnHeight ψ.1 z := by
    have h := hcol z hz
    have hM := referenceGraph φ hφ
    have hN := referenceGraph ψ hψ
    have h₁ := h (TiltedIsing.columnHeight φ.1 z)
    have h₂ := h (TiltedIsing.columnHeight ψ.1 z)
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

/-- The local rebase preserves the full cover of a designated third-stage defect. -/
theorem interfaceVertical_cover_of_referenceTransport
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (hψ : IsMonotoneSurface ψ.1)
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace) (ha : interfaceProposedGroupFootprint a ⊆ P)
    (hP : P ⊆ orientedReferenceFaces ψ.1) (d : ↥a.history.verticalDefects) :
    thirdStagePieces φ.1 (axisDefectStackCoverSlots d.val) =
      thirdStagePieces ψ.1 (axisDefectStackCoverSlots
        (interfaceComponentsTransportVerticalDefect a hψ P ha hP d)) := by
  rw [show axisDefectStackCoverSlots (interfaceComponentsTransportVerticalDefect a hψ P ha hP d) =
      axisDefectStackCoverSlots d.val by
    simp only [axisDefectStackCoverSlots, interfaceComponentsTransportVerticalDefect_support]]
  ext p
  simp only [mem_thirdStagePieces_iff]
  constructor
  · rintro ⟨i, hi, hp⟩
    exact ⟨i, hi, (interfaceVertical_piece_of_referenceTransport hψ a P ha hP d i hi).symm.trans hp⟩
  · rintro ⟨i, hi, hp⟩
    exact ⟨i, hi, (interfaceVertical_piece_of_referenceTransport hψ a P ha hP d i hi).trans hp⟩

/-- The retained vertical rows match through a diagonal shift followed by
rebasing onto the second reference. -/
theorem interfaceDiagonalAtom_verticalRows_of_referenceTransport
    {n Θ₁ Θ₂ : ℕ+} {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (a : InterfaceAtomOf M) (K : ℤ)
    (P : Set OrientedReferenceFace)
    (ha : interfaceProposedGroupFootprint (interfaceMarkedGas_actualDiagonalAtom M a K) ⊆ P)
    (hP : P ⊆ orientedReferenceFaces ψ.1) (L : ℝ) :
    let shifted := interfaceMarkedGas_actualDiagonalAtom M a K
    let b := interfaceComponentsTransportGroup shifted hψ P ha hP
    (∀ (d : ↥a.history.verticalDefects) J,
      Sum.inr J ∈ thirdStagePieces (interfaceReferenceSurface M).1 (axisDefectStackCoverSlots d.val) →
      L ≤ (J.length : ℝ) → ∃ (d' : ↥b.history.verticalDefects) (R : StraightRow),
        Sum.inr R ∈ thirdStagePieces ψ.1 (axisDefectStackCoverSlots d'.val) ∧ L ≤ (R.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) ∧
    (∀ (d' : ↥b.history.verticalDefects) R,
      Sum.inr R ∈ thirdStagePieces ψ.1 (axisDefectStackCoverSlots d'.val) →
      L ≤ (R.length : ℝ) → ∃ (d : ↥a.history.verticalDefects) (J : StraightRow),
        Sum.inr J ∈ thirdStagePieces (interfaceReferenceSurface M).1 (axisDefectStackCoverSlots d.val) ∧
        L ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) := by
  intro shifted b
  let φ := sosMixedLiftTranslateReference K (interfaceReferenceSurface M)
  have hφ : φ.1 = (sosLocalitySurfaceShift (-K,-K,-K) (interfaceReferenceSurface M)).1 := by
    funext c
    change (interfaceReferenceSurface M).1 (c - (K,K,K)) =
      (interfaceReferenceSurface M).1 (c + (-K,-K,-K))
    congr 1
  have slots (d : ↥a.history.verticalDefects) :
      axisDefectStackCoverSlots (sosMixedTranslateAxisDefect (- -K) d.val) =
        axisDefectStackCoverSlots (sosMixedTranslateAxisDefect K d.val) := by
    unfold axisDefectStackCoverSlots
    change (Set.toFinite (sosMixedAxisSupportTranslate 2 (- -K) d.val.support)).toFinset.biUnion _ =
      (Set.toFinite (sosMixedAxisSupportTranslate 2 K d.val.support)).toFinset.biUnion _
    simp only [neg_neg]
  constructor
  · intro d J hJ hlen
    let d₁ := interfaceMarkedGas_actualDiagonalVerticalEquiv M a K d
    let d₂ := interfaceComponentsTransportVerticalDefect shifted hψ P ha hP d₁
    have hd₂ : d₂ ∈ b.history.verticalDefects := by
      change d₂ ∈ interfaceComponentsTransportVerticalFamily shifted hψ P ha hP
      exact Finset.mem_image.mpr ⟨d₁, Finset.mem_univ _, rfl⟩
    obtain ⟨R, hR, hRlen, heq⟩ :=
      interfaceMarkedGas_actualVertical_diagonal_retained_row M a d (-K) L J hJ hlen
    have hR' : Sum.inr R ∈ thirdStagePieces φ.1 (axisDefectStackCoverSlots d₁.val) := by
      rw [hφ]
      change _ ∈ thirdStagePieces _ (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect K d.val))
      simpa only [slots d] using hR
    have hcover := interfaceVertical_cover_of_referenceTransport hψ shifted P ha hP d₁
    exact ⟨⟨d₂, hd₂⟩, R, hcover ▸ hR', hRlen, heq⟩
  · intro d' R hR hlen
    have hd' := d'.property
    change d'.val ∈ interfaceComponentsTransportVerticalFamily shifted hψ P ha hP at hd'
    obtain ⟨d₁, _, he⟩ := Finset.mem_image.mp hd'
    obtain ⟨d, rfl⟩ := (interfaceMarkedGas_actualDiagonalVerticalEquiv M a K).surjective d₁
    rw [← he] at hR
    have hcover := interfaceVertical_cover_of_referenceTransport hψ shifted P ha hP
      (interfaceMarkedGas_actualDiagonalVerticalEquiv M a K d)
    have hR' : Sum.inr R ∈ thirdStagePieces φ.1
        (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect K d.val)) :=
      hcover.symm ▸ hR
    rw [hφ] at hR'
    obtain ⟨J, hJ, hJlen, htiles⟩ :=
      interfaceMarkedGas_actualVertical_diagonal_retained_row_reverse M a d (-K) L R
        (by simpa only [slots d] using hR') hlen
    exact ⟨d, J, hJ, hJlen, htiles⟩

/-- Projected lower slices identify retained rows in both directions, even
when a short slice has different piece representatives. -/
theorem interfaceLower_retainedRows_of_projectedSlices
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (k : twoStepHistory n Θ₁ Θ₂ ψ hψ)
    (C : (historyOverlapGraph h).ConnectedComponent)
    (D : (historyOverlapGraph k).ConnectedComponent)
    (L : ℝ) (hL : 1 < L)
    (he : Set.range (fun i : SosStackCoverActualPieceIndex h C =>
        projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces h C i)) =
      Set.range (fun j : SosStackCoverActualPieceIndex k D =>
        projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces k D j))) :
    (∀ J, Sum.inr J ∈ lowerPieces h C → L ≤ (J.length : ℝ) →
      ∃ R, Sum.inr R ∈ lowerPieces k D ∧ L ≤ (R.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) ∧
    (∀ R, Sum.inr R ∈ lowerPieces k D → L ≤ (R.length : ℝ) →
      ∃ J, Sum.inr J ∈ lowerPieces h C ∧ L ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) := by
  have forward {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
      {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
      (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (k : twoStepHistory n Θ₁ Θ₂ ψ hψ)
      (C : (historyOverlapGraph h).ConnectedComponent) (D : (historyOverlapGraph k).ConnectedComponent)
      (hs : Set.range (fun i : SosStackCoverActualPieceIndex h C =>
          projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces h C i)) ⊆
        Set.range (fun j : SosStackCoverActualPieceIndex k D =>
          projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces k D j)))
      (J : StraightRow) (hJ : Sum.inr J ∈ lowerPieces h C) (hlen : L ≤ (J.length : ℝ)) :
      ∃ R, Sum.inr R ∈ lowerPieces k D ∧ L ≤ (R.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hJ
    obtain ⟨j, hj⟩ := hs ⟨i, congrArg (projectedPieceTiles n Θ₁ Θ₂) hi⟩
    have hc : L ≤ ((projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J)).card : ℝ) := by
      rw [sosSmallLocality_projectedRow_card J (sosStackCoverActualPieceRow_injective h C i J hi)]
      exact hlen
    rw [← hj] at hc
    have hr := (sosSmallLocality_retained_iff_projectedCard _ _ hL
      (fun j R hR => sosStackCoverActualPieceRow_injective k D j R hR) j).2 hc
    obtain ⟨R, hR, hRlen⟩ := (mem_retainedRows_iff_exists _ _ j).mp hr
    exact ⟨R, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hR⟩, hRlen,
      hj.symm.trans (congrArg (projectedPieceTiles n Θ₁ Θ₂) hR)⟩
  refine ⟨forward h k C D he.subset, ?_⟩
  intro R hR hlen
  obtain ⟨J, hJ, hJlen, htiles⟩ := forward k h D C he.symm.subset R hR hlen
  exact ⟨J, hJ, hJlen, htiles.symm⟩

/-- Atom cover rows match after translating and rebasing the atom on the
aligned window. -/
theorem interfaceDiagonalAtom_retainedRows_of_referenceTransport
    {n Θ₁ Θ₂ : ℕ+} {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (a : InterfaceAtomOf M) (K : ℤ)
    (P : Set OrientedReferenceFace)
    (ha : interfaceProposedGroupFootprint (interfaceMarkedGas_actualDiagonalAtom M a K) ⊆ P)
    (hP : P ⊆ orientedReferenceFaces ψ.1) (L : ℝ) (hL : 1 < L) :
    let shifted := interfaceMarkedGas_actualDiagonalAtom M a K
    let b := interfaceComponentsTransportGroup shifted hψ P ha hP
    (∀ J, Sum.inr J ∈ atomPieces a → L ≤ (J.length : ℝ) →
      ∃ R, Sum.inr R ∈ atomPieces b ∧ L ≤ (R.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) ∧
    (∀ R, Sum.inr R ∈ atomPieces b → L ≤ (R.length : ℝ) →
      ∃ J, Sum.inr J ∈ atomPieces a ∧ L ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) := by
  intro shifted b
  let eShift := interfaceMarkedGas_actualDiagonalLowerComponentEquiv M a K
  let ePatch := interfaceComponentsTransportLowerComponentEquiv shifted hψ P ha hP
  have lower (C : (historyOverlapGraph a.history.lower).ConnectedComponent) :=
    interfaceLower_retainedRows_of_projectedSlices shifted.history.lower b.history.lower
      (eShift C) (ePatch (eShift C)) L hL
      (interfaceLower_assembledSlices_of_referenceTransport hψ shifted (eShift C) P ha hP)
  have vertical := interfaceDiagonalAtom_verticalRows_of_referenceTransport hψ M a K P ha hP L
  constructor
  · intro J hJ hlen
    rcases (mem_atomPieces_iff a _).1 hJ with ⟨C, hC⟩ | ⟨d, hd, hD⟩
    · obtain ⟨Q, hQ, hQlen, hJQ⟩ :=
        (interfaceMarkedGas_actualDiagonalLower_rows M a K C L hL).1 J hC hlen
      obtain ⟨R, hR, hRlen, hQR⟩ := (lower C).1 Q hQ hQlen
      exact ⟨R, (mem_atomPieces_iff b _).2 (Or.inl ⟨ePatch (eShift C), hR⟩), hRlen, hJQ.trans hQR⟩
    · obtain ⟨d', R, hR, hRlen, heq⟩ := vertical.1 ⟨d, hd⟩ J hD hlen
      exact ⟨R, (mem_atomPieces_iff b _).2 (Or.inr ⟨d'.val, d'.property, hR⟩), hRlen, heq⟩
  · intro R hR hlen
    rcases (mem_atomPieces_iff b _).1 hR with ⟨D, hD⟩ | ⟨d', hd', hD⟩
    · obtain ⟨C, rfl⟩ := (eShift.trans ePatch).surjective D
      obtain ⟨Q, hQ, hQlen, hQR⟩ := (lower C).2 R hD hlen
      obtain ⟨J, hJ, hJlen, hJQ⟩ :=
        (interfaceMarkedGas_actualDiagonalLower_rows M a K C L hL).2 Q hQ hQlen
      exact ⟨J, (mem_atomPieces_iff a _).2 (Or.inl ⟨C, hJ⟩), hJlen, hJQ.trans hQR⟩
    · obtain ⟨d, J, hJ, hJlen, heq⟩ := vertical.2 ⟨d', hd'⟩ R hD hlen
      exact ⟨J, (mem_atomPieces_iff a _).2 (Or.inr ⟨d.val, d.property, hJ⟩), hJlen, heq⟩

end
end TiltedIsing.Impl.Interface
