-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualSlices
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualCover
public import TiltedIsing.Impl.Sos.SmallLocalityTubeIntrinsic
public import TiltedIsing.Impl.Sos.SmallLocalityDiagonalTranslation
public import TiltedIsing.Impl.Sos.SosMixedEnvelopesTranslationEquiv

/-! # Diagonal transport of actual lower-component incidence slices -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- For the actual isolated lower history, diagonal translation preserves
the canonical singleton or row assigned to each transported incidence. -/
theorem interfaceMarkedGas_actualLower_diagonal_piece
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent) (K : ℤ) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let Y := sosLocalitySingleHistoryShift (K,K,K) X
    ∀ i : SosStackCoverActualPieceIndex X.history X.component,
      sosStackCoverComponentPeriodicPieces X.history X.component i =
        sosStackCoverComponentPeriodicPieces Y.history Y.component
          (sosLocality_pieceShiftEquiv (K,K,K) X i) := by
  intro X Y i
  let j := sosLocality_pieceShiftEquiv (K,K,K) X i
  have htiling : surfacePlaquetteImage
      (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1 =
      surfacePlaquetteImage (interfaceReferenceSurface M).1 :=
    sosLocalitySpinShift_surfaceImage_diagonal K (interfaceReferenceSurface M).1
  apply sosStackCoverActualPieceRow_eq_of_projected_data
    X.history Y.history X.component Y.component i j
  · rw [sosStackCoverActualPieceRow_occurrence_eq, sosStackCoverActualPieceRow_occurrence_eq]
    exact (sosLocality_pieceShiftEquiv_image K X i).symm
  · intro J _
    rw [htiling]

/-- The incidence equivalence for an actual isolated lower component preserves
its projected cover pieces under a common diagonal shift. -/
theorem interfaceMarkedGas_actualLower_diagonal_slices
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent) (K : ℤ) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    ∀ i : SosStackCoverActualPieceIndex X.history X.component,
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces X.history X.component i) =
        projectedPieceTiles n Θ₁ Θ₂
          (sosStackCoverComponentPeriodicPieces
            (sosLocalitySingleHistoryShift (K,K,K) X).history
            (sosLocalitySingleHistoryShift (K,K,K) X).component
            (sosLocality_pieceShiftEquiv (K,K,K) X i)) := by
  intro X i
  exact congrArg (projectedPieceTiles n Θ₁ Θ₂)
    (interfaceMarkedGas_actualLower_diagonal_piece M a C K i)

/-- For a threshold above one, the actual lower-component incidence is retained
exactly when its diagonal translate is retained. -/
theorem interfaceMarkedGas_actualLower_diagonal_retained
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent) (K : ℤ)
    (L : ℝ) (hL : 1 < L) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let Y := sosLocalitySingleHistoryShift (K,K,K) X
    ∀ i : SosStackCoverActualPieceIndex X.history X.component,
      i ∈ retainedRows (sosStackCoverComponentPeriodicPieces X.history X.component) L ↔
      sosLocality_pieceShiftEquiv (K,K,K) X i ∈
        retainedRows (sosStackCoverComponentPeriodicPieces Y.history Y.component) L := by
  intro X Y i
  rw [sosSmallLocality_retained_iff_projectedCard
        (sosStackCoverComponentPeriodicPieces X.history X.component) L hL
        (fun i J hi => sosStackCoverActualPieceRow_injective X.history X.component i J hi),
      sosSmallLocality_retained_iff_projectedCard
        (sosStackCoverComponentPeriodicPieces Y.history Y.component) L hL
        (fun i J hi => sosStackCoverActualPieceRow_injective Y.history Y.component i J hi)]
  rw [interfaceMarkedGas_actualLower_diagonal_slices M a C K i]

/-- Diagonal transport preserves the actual isolated lower-component enlargement. -/
theorem interfaceMarkedGas_actualLower_diagonal_pattern
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent) (K : ℤ)
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let Y := sosLocalitySingleHistoryShift (K,K,K) X
    sosEnlargedComponentPattern S Y.history Y.component =
      sosEnlargedComponentPattern S X.history X.component := by
  intro X Y
  have hT : sosStackCoverComponentPeriodicTiles Y.history Y.component =
      sosStackCoverComponentPeriodicTiles X.history X.component :=
    sosLocalityHistoryShift_componentTiles K X.history X.component
  have hE : sosComponentTotalExcess Y.history Y.component =
      sosComponentTotalExcess X.history X.component := by
    rw [← sosSingleComponentHistory_excess_eq_component Y,
      ← sosSingleComponentHistory_excess_eq_component X]
    exact sosLocalityHistoryShift_excess (K,K,K) X.history
  by_cases hx : ((sosStackCoverComponentPeriodicTiles X.history X.component).card : ℝ) /
      Real.sqrt β ≤ sosComponentTotalExcess X.history X.component
  · have hy : ((sosStackCoverComponentPeriodicTiles Y.history Y.component).card : ℝ) /
        Real.sqrt β ≤ sosComponentTotalExcess Y.history Y.component := by rwa [hT,hE]
    simpa only [sosEnlargedComponentPattern,dif_pos hx,dif_pos hy] using hT
  · have hy : sosComponentTotalExcess Y.history Y.component <
        ((sosStackCoverComponentPeriodicTiles Y.history Y.component).card : ℝ) / Real.sqrt β := by
      rw [hT,hE]
      exact lt_of_not_ge hx
    have wx := sosEnlargedComponentPattern_isWitness_of_lowExcess S X.history X.component (lt_of_not_ge hx)
    have wy := sosEnlargedComponentPattern_isWitness_of_lowExcess S Y.history Y.component hy
    have htiling : surfacePlaquetteImage (sosLocalitySurfaceShift (K,K,K)
        (interfaceReferenceSurface M)).1 = surfacePlaquetteImage (interfaceReferenceSurface M).1 :=
      sosLocalitySpinShift_surfaceImage_diagonal K (interfaceReferenceSurface M).1
    apply Finset.coe_injective
    rw [wx.construction,wy.construction,hT,htiling]
    symm
    apply sosSmallLocality_periodicWitness_eq_of_projectedSlices
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)) _ _ _
      (sosLocality_pieceShiftEquiv (K,K,K) X) _ _ S.historyLength_gt_one
    · intro i J hi
      exact ⟨sosStackCoverActualPieceRow_subset X.history X.component i J hi,
        sosStackCoverActualPieceRow_injective X.history X.component i J hi⟩
    · intro i J hi
      have hsub := sosStackCoverActualPieceRow_subset Y.history Y.component i J hi
      rw [htiling] at hsub
      exact ⟨hsub,sosStackCoverActualPieceRow_injective Y.history Y.component i J hi⟩
    · intro i
      exact interfaceMarkedGas_actualLower_diagonal_slices M a C K i

/-- The projected incidence slices of the lower cover in the assembled
history agree with those of its isolated diagonal translate. -/
theorem interfaceMarkedGas_actualLower_diagonal_assembled_slices
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent) (K : ℤ) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let Y := sosLocalitySingleHistoryShift (K,K,K) X
    Set.range (fun i : SosStackCoverActualPieceIndex a.history.lower C =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i)) =
    Set.range (fun j : SosStackCoverActualPieceIndex Y.history Y.component =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces Y.history Y.component j)) := by
  intro X Y
  have hiso := sosIsolatedOccurrence_range a.history.lower C
  have hfirst : Set.range (fun i : SosStackCoverActualPieceIndex a.history.lower C =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i)) =
    Set.range (fun i : SosStackCoverActualPieceIndex X.history X.component =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces X.history X.component i)) := by
    simpa only [sosStackCoverComponentPeriodicPieces, ← sosStackCoverActualPieceRow_occurrence_eq] using hiso
  apply hfirst.trans
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨sosLocality_pieceShiftEquiv (K,K,K) X i,
      (interfaceMarkedGas_actualLower_diagonal_slices M a C K i).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := (sosLocality_pieceShiftEquiv (K,K,K) X).surjective j
    exact ⟨i, interfaceMarkedGas_actualLower_diagonal_slices M a C K i⟩

/-- Retained lower-cover rows match by projected tiles after the diagonal shift. -/
theorem interfaceMarkedGas_actualLower_diagonal_assembled_rows
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent) (K : ℤ)
    (L : ℝ) (hL : 1 < L) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let Y := sosLocalitySingleHistoryShift (K,K,K) X
    (∀ J, Sum.inr J ∈ lowerPieces a.history.lower C → L ≤ (J.length : ℝ) →
      ∃ R, Sum.inr R ∈ lowerPieces Y.history Y.component ∧ L ≤ (R.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) ∧
    (∀ R, Sum.inr R ∈ lowerPieces Y.history Y.component → L ≤ (R.length : ℝ) →
      ∃ J, Sum.inr J ∈ lowerPieces a.history.lower C ∧ L ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) := by
  intro X Y
  have hrange := interfaceMarkedGas_actualLower_diagonal_assembled_slices M a C K
  change Set.range (fun i : SosStackCoverActualPieceIndex a.history.lower C =>
    projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i)) =
    Set.range (fun j : SosStackCoverActualPieceIndex Y.history Y.component =>
    projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces Y.history Y.component j)) at hrange
  constructor
  · intro J hJ hlen
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hJ
    have hm : projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) ∈
        Set.range (fun i : SosStackCoverActualPieceIndex a.history.lower C =>
          projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i)) :=
      ⟨i, congrArg (projectedPieceTiles n Θ₁ Θ₂) hi⟩
    rw [hrange] at hm
    obtain ⟨j, hj⟩ := hm
    have hc : L ≤ ((projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J)).card : ℝ) := by
      rw [sosSmallLocality_projectedRow_card J (sosStackCoverActualPieceRow_injective _ _ i J hi)]
      exact hlen
    rw [← hj] at hc
    have hr := (sosSmallLocality_retained_iff_projectedCard _ _ hL
      (fun j R h => sosStackCoverActualPieceRow_injective _ _ j R h) j).2 hc
    obtain ⟨R, hR, hlenR⟩ := (mem_retainedRows_iff_exists _ _ j).1 hr
    exact ⟨R, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hR⟩, hlenR,
      hj.symm.trans (congrArg (projectedPieceTiles n Θ₁ Θ₂) hR)⟩
  · intro R hR hlen
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hR
    have hm : projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) ∈
        Set.range (fun j : SosStackCoverActualPieceIndex Y.history Y.component =>
          projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces Y.history Y.component j)) :=
      ⟨j, congrArg (projectedPieceTiles n Θ₁ Θ₂) hj⟩
    rw [← hrange] at hm
    obtain ⟨i, hi⟩ := hm
    have hc : L ≤ ((projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)).card : ℝ) := by
      rw [sosSmallLocality_projectedRow_card R (sosStackCoverActualPieceRow_injective _ _ j R hj)]
      exact hlen
    rw [← hi] at hc
    have hr := (sosSmallLocality_retained_iff_projectedCard _ _ hL
      (fun i J h => sosStackCoverActualPieceRow_injective _ _ i J h) i).2 hc
    obtain ⟨J, hJ, hlenJ⟩ := (mem_retainedRows_iff_exists _ _ i).1 hr
    exact ⟨J, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hJ⟩, hlenJ,
      (congrArg (projectedPieceTiles n Θ₁ Θ₂) hJ).symm.trans hi⟩

/-- A complete vertical wall of the actual reference is unchanged in the
honeycomb coordinates when both its surface and its column are shifted diagonally. -/
theorem interfaceMarkedGas_actualVertical_diagonal_row
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (K : ℤ) (x : Square) (j : Fin 2) :
    verticalWallRow (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
      (x - (K,K)) j = verticalWallRow (interfaceReferenceSurface M).1 x j := by
  let φ := interfaceReferenceSurface M
  have hh (z : Square) :
      TiltedIsing.columnHeight (sosLocalitySurfaceShift (K,K,K) φ).1 z =
        TiltedIsing.columnHeight φ.1 (z + (K,K)) - K := by
    exact latticeShiftReference_column (K,K,K)
      (planarHistory_reference φ (sosPhysicalImageReference_monotone M)) z
  have hx : x - (K,K) + (K,K) = x := by ext <;> simp [Prod.sub_def, Prod.add_def]
  have hn : verticalNeighbor (x - (K,K)) j + (K,K) = verticalNeighbor x j := by
    fin_cases j <;> ext <;> simp [verticalNeighbor, Prod.sub_def, Prod.add_def] <;> omega
  have h₁ := hh (x - (K,K))
  rw [hx] at h₁
  have h₂ := hh (verticalNeighbor (x - (K,K)) j)
  rw [hn] at h₂
  change TiltedIsing.columnHeight (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1 (x - (K,K)) = _ at h₁
  change TiltedIsing.columnHeight (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1 (verticalNeighbor (x - (K,K)) j) = _ at h₂
  dsimp only [φ] at h₁ h₂
  simp only [verticalWallRow, h₁, h₂]
  fin_cases j <;> simp [Prod.sub_def, Prod.ext_iff] <;> omega

/-- The chosen representative of a diagonally shifted vertical slot differs
from the shifted original representative by a physical period. -/
theorem interfaceMarkedGas_actualVertical_diagonal_slot_period
    {n Θ₁ Θ₂ : ℕ+} (s : VSlot n Θ₁ Θ₂) (K : ℤ) :
    ∃ γ ∈ physicalLattice n Θ₁ Θ₂,
      (γ.1, γ.2.1) = slotRep (s - (QuotientAddGroup.mk (K,K) : VSlot n Θ₁ Θ₂)) -
        (slotRep s - (K,K)) := by
  have heq : (QuotientAddGroup.mk
      (slotRep (s - (QuotientAddGroup.mk (K,K) : VSlot n Θ₁ Θ₂))) : VSlot n Θ₁ Θ₂) =
      QuotientAddGroup.mk (slotRep s - (K,K)) := by
    rw [mk_slotRep, QuotientAddGroup.mk_sub, mk_slotRep]
  exact exists_physicalPeriod_of_mem_range (QuotientAddGroup.eq_iff_sub_mem.mp heq)

/-- Diagonal translation preserves valid vertical cover indices for the actual
slot set of a vertical defect. -/
theorem interfaceMarkedGas_actualVertical_diagonal_valid
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (d : ↥a.history.verticalDefects)
    (K : ℤ) (s : VSlot n Θ₁ Θ₂) (j : Fin 3) :
    let q : VSlot n Θ₁ Θ₂ := QuotientAddGroup.mk (K,K)
    let S := axisDefectStackCoverSlots d.val
    ThirdValid (S.image (fun x => x - q)) (s - q, j) ↔ ThirdValid S (s,j) := by
  intro q S
  have hn (x : VSlot n Θ₁ Θ₂) (w : Fin 2) :
      (QuotientAddGroup.mk (verticalNeighbor (slotRep x) w) : VSlot n Θ₁ Θ₂) =
        x + QuotientAddGroup.mk (verticalNeighbor (0,0) w) := by
    have he : verticalNeighbor (slotRep x) w =
        slotRep x + verticalNeighbor (0,0) w := by
      fin_cases w <;> ext <;> simp [verticalNeighbor, Prod.add_def]
    rw [he, QuotientAddGroup.mk_add, mk_slotRep]
  have himage (x : VSlot n Θ₁ Θ₂) :
      x - q ∈ S.image (fun y => y - q) ↔ x ∈ S := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, he⟩
      have : y = x := by have := congrArg (fun z => z + q) he; simpa using this
      simpa [this] using hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  simp only [ThirdValid, hn]
  rw [himage]
  have heq : s - q + QuotientAddGroup.mk (verticalNeighbor (0,0) (kindWall j)) =
      (s + QuotientAddGroup.mk (verticalNeighbor (0,0) (kindWall j))) - q := by abel
  rw [heq, himage]

/-- The translated actual vertical defect carries exactly the shifted quotient slots. -/
theorem interfaceMarkedGas_actualVertical_diagonal_slots
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (d : ↥a.history.verticalDefects) (K : ℤ) :
    axisDefectStackCoverSlots (sosMixedTranslateAxisDefect (-K) d.val) =
      (axisDefectStackCoverSlots d.val).image
        (fun x => x - (QuotientAddGroup.mk (K,K) : VSlot n Θ₁ Θ₂)) := by
  have h := sosMixedTranslateAxisDefectStackCoverSlots (-K) d.val
    (a.history.verticalNonempty d.val d.property)
  convert h using 1
  congr 1

/-- Validity of each actual vertical cover index is preserved by the defect shift. -/
theorem interfaceMarkedGas_actualVertical_diagonal_shift_valid
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (d : ↥a.history.verticalDefects) (K : ℤ)
    (s : VSlot n Θ₁ Θ₂) (j : Fin 3) :
    ThirdValid (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect (-K) d.val))
      (s - QuotientAddGroup.mk (K,K), j) ↔
      ThirdValid (axisDefectStackCoverSlots d.val) (s,j) := by
  rw [interfaceMarkedGas_actualVertical_diagonal_slots M a d K]
  exact interfaceMarkedGas_actualVertical_diagonal_valid M a d K s j

/-- The height of the actual reference transforms by the vertical component of
each physical period. -/
theorem interfaceMarkedGas_actualReference_height_period
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (γ : Cube) (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) (x : Square) :
    TiltedIsing.columnHeight (interfaceReferenceSurface M).1 (x + (γ.1, γ.2.1)) =
      TiltedIsing.columnHeight (interfaceReferenceSurface M).1 x + γ.2.2 := by
  let φ := interfaceReferenceSurface M
  have hs : sosLocalitySpinShift γ φ.1 = φ.1 := by
    funext c
    exact (physicalFootprintReference φ (sosPhysicalImageReference_monotone M)).periodic c γ hγ
  have hh := latticeShiftReference_column γ
    (planarHistory_reference φ (sosPhysicalImageReference_monotone M)) x
  change TiltedIsing.columnHeight (sosLocalitySpinShift γ φ.1) x =
    TiltedIsing.columnHeight φ.1 (x + (γ.1, γ.2.1)) - γ.2.2 at hh
  rw [hs] at hh
  dsimp only [φ] at hh
  omega

/-- The actual wall length is independent of the representative of a vertical slot. -/
theorem interfaceMarkedGas_actualVertical_period_length
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (γ : Cube) (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) (x : Square) (j : Fin 2) :
    (verticalWallRow (interfaceReferenceSurface M).1 (x + (γ.1, γ.2.1)) j).length =
      (verticalWallRow (interfaceReferenceSurface M).1 x j).length := by
  have hn : verticalNeighbor (x + (γ.1, γ.2.1)) j =
      verticalNeighbor x j + (γ.1, γ.2.1) := by
    fin_cases j <;> ext <;> simp [verticalNeighbor, Prod.add_def] <;> omega
  simp only [verticalWallRow, hn, interfaceMarkedGas_actualReference_height_period M γ hγ]
  congr 1 <;> omega

/-- The matched actual vertical slots carry walls of the same length. -/
theorem interfaceMarkedGas_actualVertical_diagonal_slot_length
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (K : ℤ) (s : VSlot n Θ₁ Θ₂) (j : Fin 2) :
    (verticalWallRow (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
      (slotRep (s - QuotientAddGroup.mk (K,K))) j).length =
    (verticalWallRow (interfaceReferenceSurface M).1 (slotRep s) j).length := by
  obtain ⟨γ, hγ, he⟩ := interfaceMarkedGas_actualVertical_diagonal_slot_period s K
  have hx : slotRep (s - QuotientAddGroup.mk (K,K)) =
      (slotRep s + (γ.1, γ.2.1)) - (K,K) := by
    ext <;> simp [Prod.add_def, Prod.sub_def] at * <;> omega
  rw [hx, interfaceMarkedGas_actualVertical_diagonal_row,
    interfaceMarkedGas_actualVertical_period_length M γ hγ]

/-- A physical period translates the actual wall row by its diagonal projection. -/
theorem interfaceMarkedGas_actualVertical_period_row
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (γ : Cube) (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) (x : Square) (j : Fin 2) :
    verticalWallRow (interfaceReferenceSurface M).1 (x + (γ.1, γ.2.1)) j =
      translatedRow (diagProj γ) (verticalWallRow (interfaceReferenceSurface M).1 x j) := by
  have hh := interfaceMarkedGas_actualReference_height_period M γ hγ x
  have hl := interfaceMarkedGas_actualVertical_period_length M γ hγ x j
  cases j using Fin.cases <;>
    simp_all [verticalWallRow, translatedRow, verticalWallNormal, diagProj, Prod.add_def,
      StraightRow.mk.injEq] <;> omega

/-- Matched actual vertical slots have identical projected wall tiles. -/
theorem interfaceMarkedGas_actualVertical_diagonal_slot_projected
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (K : ℤ) (s : VSlot n Θ₁ Θ₂) (j : Fin 2) :
    projectedPieceTiles n Θ₁ Θ₂ (Sum.inr
      (verticalWallRow (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
        (slotRep (s - QuotientAddGroup.mk (K,K))) j)) =
    projectedPieceTiles n Θ₁ Θ₂ (Sum.inr
      (verticalWallRow (interfaceReferenceSurface M).1 (slotRep s) j)) := by
  obtain ⟨γ, hγ, he⟩ := interfaceMarkedGas_actualVertical_diagonal_slot_period s K
  have hx : slotRep (s - QuotientAddGroup.mk (K,K)) =
      (slotRep s + (γ.1, γ.2.1)) - (K,K) := by
    ext <;> simp [Prod.add_def, Prod.sub_def] at * <;> omega
  rw [hx, interfaceMarkedGas_actualVertical_diagonal_row,
    interfaceMarkedGas_actualVertical_period_row M γ hγ]
  have hd : diagProj γ ∈ diagonalLattice n Θ₁ Θ₂ := by
    rcases hγ with ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  simp only [projectedPieceTiles, StraightRow.tiles, Finset.image_image]
  ext q
  simp only [Finset.mem_image, Function.comp_apply, translatedRow_tile]
  change (∃ i ∈ Finset.range (verticalWallRow (interfaceReferenceSurface M).1 (slotRep s) j).length,
    projectPeriodicTile n Θ₁ Θ₂ (translatedEdge (diagProj γ)
      ((verticalWallRow (interfaceReferenceSurface M).1 (slotRep s) j).tile i)) = q) ↔ _
  simp only [planarHistory_projection_translate_period (diagProj γ) hd]

/-- Every retained actual third-stage row has a matching shifted row with the
same projected tiles and length. -/
theorem interfaceMarkedGas_actualVertical_diagonal_retained_row
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (d : ↥a.history.verticalDefects) (K : ℤ)
    (L : ℝ) (J : StraightRow)
    (hJ : Sum.inr J ∈ thirdStagePieces (interfaceReferenceSurface M).1
      (axisDefectStackCoverSlots d.val)) (hL : L ≤ (J.length : ℝ)) :
    ∃ R, Sum.inr R ∈ thirdStagePieces
      (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
      (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect (-K) d.val)) ∧
      L ≤ (R.length : ℝ) ∧
      projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) := by
  obtain ⟨⟨s, k⟩, hv, hp⟩ := (mem_thirdStagePieces_iff _ _ _).mp hJ
  have hk : k ≠ 0 := by
    intro hk
    simp [thirdPieceOf, hk] at hp
  have hrow : verticalWallRow (interfaceReferenceSurface M).1 (slotRep s) (kindWall k) = J := by
    simpa [thirdPieceOf, hk] using hp
  let R := verticalWallRow (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
    (slotRep (s - QuotientAddGroup.mk (K,K))) (kindWall k)
  refine ⟨R, ?_, ?_, ?_⟩
  · apply (mem_thirdStagePieces_iff _ _ _).mpr
    refine ⟨(s - QuotientAddGroup.mk (K,K), k), ?_, ?_⟩
    · exact (interfaceMarkedGas_actualVertical_diagonal_shift_valid M a d K s k).2 hv
    · simp [thirdPieceOf, hk, R]
  · rw [show R.length = J.length by
      rw [show R = verticalWallRow (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
        (slotRep (s - QuotientAddGroup.mk (K,K))) (kindWall k) by rfl,
        interfaceMarkedGas_actualVertical_diagonal_slot_length, hrow]]
    exact hL
  · simpa only [R, hrow] using
      (interfaceMarkedGas_actualVertical_diagonal_slot_projected M K s (kindWall k)).symm

/-- Every retained shifted third-stage row comes from a matching actual row. -/
theorem interfaceMarkedGas_actualVertical_diagonal_retained_row_reverse
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (d : ↥a.history.verticalDefects) (K : ℤ)
    (L : ℝ) (R : StraightRow)
    (hR : Sum.inr R ∈ thirdStagePieces
      (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
      (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect (-K) d.val)))
    (hL : L ≤ (R.length : ℝ)) :
    ∃ J, Sum.inr J ∈ thirdStagePieces (interfaceReferenceSurface M).1
      (axisDefectStackCoverSlots d.val) ∧ L ≤ (J.length : ℝ) ∧
      projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) := by
  obtain ⟨⟨s, k⟩, hv, hp⟩ := (mem_thirdStagePieces_iff _ _ _).mp hR
  have hk : k ≠ 0 := by
    intro hk
    simp [thirdPieceOf, hk] at hp
  have hrow : verticalWallRow (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
      (slotRep s) (kindWall k) = R := by
    simpa [thirdPieceOf, hk] using hp
  let q : VSlot n Θ₁ Θ₂ := QuotientAddGroup.mk (K,K)
  have hs : s + q - q = s := add_sub_cancel_right s q
  let J := verticalWallRow (interfaceReferenceSurface M).1 (slotRep (s + q)) (kindWall k)
  have hv' : ThirdValid (axisDefectStackCoverSlots d.val) (s + q, k) := by
    apply (interfaceMarkedGas_actualVertical_diagonal_shift_valid M a d K (s + q) k).1
    change ThirdValid (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect (-K) d.val))
      (s + q - q, k)
    rw [hs]
    exact hv
  refine ⟨J, ?_, ?_, ?_⟩
  · exact (mem_thirdStagePieces_iff _ _ _).mpr ⟨(s + q,k), hv', by simp [thirdPieceOf, hk, J]⟩
  · have he := interfaceMarkedGas_actualVertical_diagonal_slot_length M K (s + q) (kindWall k)
    change (verticalWallRow (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
      (slotRep (s + q - q)) (kindWall k)).length = J.length at he
    rw [hs, hrow] at he
    rw [← he]
    exact hL
  · have he := interfaceMarkedGas_actualVertical_diagonal_slot_projected M K (s + q) (kindWall k)
    change projectedPieceTiles n Θ₁ Θ₂ (Sum.inr (verticalWallRow
      (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
      (slotRep (s + q - q)) (kindWall k))) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) at he
    rw [hs, hrow] at he
    exact he.symm

/-- The shifted row corresponding to an actual retained vertical row has the
same projected tube, and that tube belongs to the actual gas pattern. -/
theorem interfaceMarkedGas_actualVertical_diagonal_retained_tube
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (d : ↥a.history.verticalDefects) (K : ℤ)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B.1 W)
    (J : StraightRow)
    (hJ : Sum.inr J ∈ thirdStagePieces (interfaceReferenceSurface M).1
      (axisDefectStackCoverSlots d.val)) (hL : historyLength β ≤ (J.length : ℝ)) :
    ∃ R, Sum.inr R ∈ thirdStagePieces
      (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
      (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect (-K) d.val)) ∧
      historyLength β ≤ (R.length : ℝ) ∧
      projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) ∧
      projectedTube n Θ₁ Θ₂
          (surfacePlaquetteImage (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1)
          R (historyRadius β) ⊆
        (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
          ((interfaceMarkedGasData U hn M β t).pattern g) : Set _) := by
  obtain ⟨R, hR, hlen, heq⟩ :=
    interfaceMarkedGas_actualVertical_diagonal_retained_row M a d K (historyLength β) J hJ hL
  have hfamily : Sum.inr J ∈ familyPieces B.1 :=
    (familyPieces_row_mem_iff B.1 J).2
      ⟨a, ha, (mem_atomPieces_iff a _).2 (Or.inr ⟨d.val, d.property, hJ⟩)⟩
  have hsource := interfaceMarkedGas_actualRetainedRow_tube_subset_pattern U hn M β t g B hB W hW
    ⟨_, hfamily⟩ J rfl hL
  let φ := physicalFootprintReference (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
  let ψ := sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)
  have hψ := sosLocalitySurfaceShift_monotone (K,K,K) (interfaceReferenceSurface M)
    (sosPhysicalImageReference_monotone M)
  have htiling : surfacePlaquetteImage ψ.1 = surfacePlaquetteImage φ.spin :=
    sosLocalitySpinShift_surfaceImage_diagonal K (interfaceReferenceSurface M).1
  have hJsub := (familyPieces_rows B.1 hfamily rfl).1
  have hRsub := (thirdStagePieces_rows hψ (referenceGraph ψ hψ) hR rfl).1
  rw [htiling] at hRsub
  have htube := sosSmallLocality_projectedTube_eq_of_tileImage_eq φ J R (historyRadius β)
    hJsub hRsub (by simpa only [projectedPieceTiles] using heq)
  refine ⟨R, hR, hlen, heq, ?_⟩
  rw [htiling, ← htube]
  exact hsource

/-- Retained lower rows of an actual component have shifted rows whose tubes
are contained in the same actual gas pattern. -/
theorem interfaceMarkedGas_actualLower_diagonal_retained_tube
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent) (K : ℤ)
    (hthreshold : 1 < historyLength β)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B.1 W)
    (J : StraightRow) (hJ : Sum.inr J ∈ lowerPieces a.history.lower C)
    (hL : historyLength β ≤ (J.length : ℝ)) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let Y := sosLocalitySingleHistoryShift (K,K,K) X
    ∃ R, Sum.inr R ∈ lowerPieces Y.history Y.component ∧
      historyLength β ≤ (R.length : ℝ) ∧
      projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) ∧
      projectedTube n Θ₁ Θ₂
          (surfacePlaquetteImage (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1)
          R (historyRadius β) ⊆
        (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
          ((interfaceMarkedGasData U hn M β t).pattern g) : Set _) := by
  intro X Y
  obtain ⟨R, hR, hlen, heq⟩ :=
    (interfaceMarkedGas_actualLower_diagonal_assembled_rows M a C K (historyLength β) hthreshold).1 J hJ hL
  have hfamily : Sum.inr J ∈ familyPieces B.1 :=
    (familyPieces_row_mem_iff B.1 J).2
      ⟨a, ha, (mem_atomPieces_iff a _).2 (Or.inl ⟨C, hJ⟩)⟩
  have hsource := interfaceMarkedGas_actualRetainedRow_tube_subset_pattern U hn M β t g B hB W hW
    ⟨_, hfamily⟩ J rfl hL
  let φ := physicalFootprintReference (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
  let ψ := sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)
  have htiling : surfacePlaquetteImage ψ.1 = surfacePlaquetteImage φ.spin :=
    sosLocalitySpinShift_surfaceImage_diagonal K (interfaceReferenceSurface M).1
  have hJsub := (familyPieces_rows B.1 hfamily rfl).1
  have hRsub := (lowerPieces_rows Y.history Y.component hR rfl).1
  rw [htiling] at hRsub
  have htube := sosSmallLocality_projectedTube_eq_of_tileImage_eq φ J R (historyRadius β)
    hJsub hRsub (by simpa only [projectedPieceTiles] using heq)
  refine ⟨R, hR, hlen, heq, ?_⟩
  rw [htiling, ← htube]
  exact hsource

/-- Every retained shifted vertical row has a tube contained in the actual
source gas pattern. -/
theorem interfaceMarkedGas_actualVertical_diagonal_retained_tube_reverse
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (d : ↥a.history.verticalDefects) (K : ℤ)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B.1 W)
    (R : StraightRow)
    (hR : Sum.inr R ∈ thirdStagePieces
      (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
      (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect (-K) d.val)))
    (hL : historyLength β ≤ (R.length : ℝ)) :
    projectedTube n Θ₁ Θ₂
      (surfacePlaquetteImage (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1)
      R (historyRadius β) ⊆
      (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
        ((interfaceMarkedGasData U hn M β t).pattern g) : Set _) := by
  obtain ⟨J, hJ, hlen, heq⟩ :=
    interfaceMarkedGas_actualVertical_diagonal_retained_row_reverse M a d K (historyLength β) R hR hL
  obtain ⟨R', hR', _, heq', htube⟩ :=
    interfaceMarkedGas_actualVertical_diagonal_retained_tube U hn M β t g B hB a ha d K W hW J hJ hlen
  let ψ := sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)
  have hψ := sosLocalitySurfaceShift_monotone (K,K,K) (interfaceReferenceSurface M)
    (sosPhysicalImageReference_monotone M)
  let φ := physicalFootprintReference ψ hψ
  have hRsub := (thirdStagePieces_rows hψ (referenceGraph ψ hψ) hR rfl).1
  have hR'sub := (thirdStagePieces_rows hψ (referenceGraph ψ hψ) hR' rfl).1
  have he := sosSmallLocality_projectedTube_eq_of_tileImage_eq φ R R' (historyRadius β)
    hRsub hR'sub (by simpa only [projectedPieceTiles] using heq.symm.trans heq')
  dsimp [φ, physicalFootprintReference, ψ] at he
  rw [he]
  exact htube

/-- Every retained shifted lower row has a tube in the actual gas pattern. -/
theorem interfaceMarkedGas_actualLower_diagonal_retained_tube_reverse
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent) (K : ℤ)
    (hthreshold : 1 < historyLength β)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B.1 W) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let Y := sosLocalitySingleHistoryShift (K,K,K) X
    ∀ R, Sum.inr R ∈ lowerPieces Y.history Y.component →
      historyLength β ≤ (R.length : ℝ) →
      projectedTube n Θ₁ Θ₂
        (surfacePlaquetteImage (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1)
        R (historyRadius β) ⊆
        (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
          ((interfaceMarkedGasData U hn M β t).pattern g) : Set _) := by
  intro X Y R hR hL
  obtain ⟨J, hJ, hlen, heq⟩ :=
    (interfaceMarkedGas_actualLower_diagonal_assembled_rows M a C K (historyLength β) hthreshold).2 R hR hL
  obtain ⟨R', hR', _, heq', htube⟩ :=
    interfaceMarkedGas_actualLower_diagonal_retained_tube U hn M β t g B hB a ha C K hthreshold W hW J hJ hlen
  let ψ := sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)
  have hψ := sosLocalitySurfaceShift_monotone (K,K,K) (interfaceReferenceSurface M)
    (sosPhysicalImageReference_monotone M)
  let φ := physicalFootprintReference ψ hψ
  have hRsub := (lowerPieces_rows Y.history Y.component hR rfl).1
  have hR'sub := (lowerPieces_rows Y.history Y.component hR' rfl).1
  have he := sosSmallLocality_projectedTube_eq_of_tileImage_eq φ R R' (historyRadius β)
    hRsub hR'sub (by simpa only [projectedPieceTiles] using heq.symm.trans heq')
  dsimp [φ, physicalFootprintReference, ψ] at he
  rw [he]
  exact htube

/-- Reverse row and tube correspondence for the actual shifted lower component. -/
theorem interfaceMarkedGas_actualLower_diagonal_rowTube_reverse
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent) (K : ℤ)
    (L R : ℝ) (hL : 1 < L) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let Y := sosLocalitySingleHistoryShift (K,K,K) X
    ∀ Q, Sum.inr Q ∈ lowerPieces Y.history Y.component → L ≤ (Q.length : ℝ) →
      ∃ J, Sum.inr J ∈ lowerPieces a.history.lower C ∧ L ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr Q) ∧
        projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface M).1) J R =
        projectedTube n Θ₁ Θ₂
          (surfacePlaquetteImage (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1) Q R := by
  intro X Y Q hQ hlen
  let φ := physicalFootprintReference (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
  have ht : surfacePlaquetteImage (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1 =
      surfacePlaquetteImage φ.spin :=
    sosLocalitySpinShift_surfaceImage_diagonal K (interfaceReferenceSurface M).1
  obtain ⟨J, hJ, hJlen, heq⟩ :=
    (interfaceMarkedGas_actualLower_diagonal_assembled_rows M a C K L hL).2 Q hQ hlen
  have hj := (lowerPieces_rows a.history.lower C hJ rfl).1
  have hq := (lowerPieces_rows Y.history Y.component hQ rfl).1
  rw [ht] at hq
  have he := sosSmallLocality_projectedTube_eq_of_tileImage_eq φ J Q R hj hq
    (by simpa only [projectedPieceTiles] using heq)
  exact ⟨J, hJ, hJlen, heq, by rw [ht]; exact he⟩

/-- The enlargement of an actual lower component is unchanged by a diagonal shift. -/
theorem interfaceMarkedGas_actualLower_diagonal_enlargement
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent) (K : ℤ)
    (L R : ℝ) (hL : 1 < L) (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let Y := sosLocalitySingleHistoryShift (K,K,K) X
    periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface M).1)
      T (fun i : ↥(lowerPieces a.history.lower C) => i.1) L R =
    periodicStackEnlargement n Θ₁ Θ₂
      (surfacePlaquetteImage (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1)
      T (fun i : ↥(lowerPieces Y.history Y.component) => i.1) L R := by
  intro X Y
  let φ := physicalFootprintReference (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
  have ht : surfacePlaquetteImage (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1 =
      surfacePlaquetteImage φ.spin :=
    sosLocalitySpinShift_surfaceImage_diagonal K (interfaceReferenceSurface M).1
  have rows := interfaceMarkedGas_actualLower_diagonal_assembled_rows M a C K L hL
  apply interfacePeriodicEnlargement_eq_of_rowObservables n Θ₁ Θ₂ _ _ T _ _ L R
  · rintro J ⟨i, hi⟩ hlen
    have hJ : Sum.inr J ∈ lowerPieces a.history.lower C := hi ▸ i.property
    obtain ⟨Q, hQ, hQlen, heq⟩ := rows.1 J hJ hlen
    have hj := (lowerPieces_rows a.history.lower C hJ rfl).1
    have hq := (lowerPieces_rows Y.history Y.component hQ rfl).1
    rw [ht] at hq
    have he := sosSmallLocality_projectedTube_eq_of_tileImage_eq φ J Q R hj hq
      (by simpa only [projectedPieceTiles] using heq)
    exact ⟨Q, ⟨⟨_, hQ⟩, rfl⟩, hQlen, heq, by rw [ht]; exact he⟩
  · rintro Q ⟨i, hi⟩ hlen
    have hQ : Sum.inr Q ∈ lowerPieces Y.history Y.component := hi ▸ i.property
    obtain ⟨J, hJ, hJlen, heq, htube⟩ :=
      interfaceMarkedGas_actualLower_diagonal_rowTube_reverse M a C K L R hL Q hQ hlen
    exact ⟨J, ⟨⟨_, hJ⟩, rfl⟩, hJlen, heq, htube⟩

/-- The enlargement of an actual vertical defect is unchanged by a diagonal shift. -/
theorem interfaceMarkedGas_actualVertical_diagonal_enlargement
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (d : ↥a.history.verticalDefects) (K : ℤ)
    (L R : ℝ) (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface M).1)
      T (fun i : ↥(thirdStagePieces (interfaceReferenceSurface M).1
        (axisDefectStackCoverSlots d.val)) => i.1) L R =
    periodicStackEnlargement n Θ₁ Θ₂
      (surfacePlaquetteImage (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1)
      T (fun i : ↥(thirdStagePieces
        (sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)).1
        (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect (-K) d.val))) => i.1) L R := by
  let φ := physicalFootprintReference (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
  let ψ := sosLocalitySurfaceShift (K,K,K) (interfaceReferenceSurface M)
  have hψ := sosLocalitySurfaceShift_monotone (K,K,K) (interfaceReferenceSurface M)
    (sosPhysicalImageReference_monotone M)
  have ht : surfacePlaquetteImage ψ.1 = surfacePlaquetteImage φ.spin :=
    sosLocalitySpinShift_surfaceImage_diagonal K (interfaceReferenceSurface M).1
  apply interfacePeriodicEnlargement_eq_of_rowObservables n Θ₁ Θ₂ _ _ T _ _ L R
  · rintro J ⟨i, hi⟩ hlen
    have hJ : Sum.inr J ∈ thirdStagePieces (interfaceReferenceSurface M).1
        (axisDefectStackCoverSlots d.val) := hi ▸ i.property
    obtain ⟨Q, hQ, hQlen, heq⟩ :=
      interfaceMarkedGas_actualVertical_diagonal_retained_row M a d K L J hJ hlen
    have hj := (thirdStagePieces_rows (sosPhysicalImageReference_monotone M)
      (referenceGraph (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)) hJ rfl).1
    have hq := (thirdStagePieces_rows hψ (referenceGraph ψ hψ) hQ rfl).1
    rw [ht] at hq
    have he := sosSmallLocality_projectedTube_eq_of_tileImage_eq φ J Q R hj hq
      (by simpa only [projectedPieceTiles] using heq)
    exact ⟨Q, ⟨⟨_, hQ⟩, rfl⟩, hQlen, heq, by rw [ht]; exact he⟩
  · rintro Q ⟨i, hi⟩ hlen
    have hQ : Sum.inr Q ∈ thirdStagePieces ψ.1
        (axisDefectStackCoverSlots (sosMixedTranslateAxisDefect (-K) d.val)) := hi ▸ i.property
    obtain ⟨J, hJ, hJlen, heq⟩ :=
      interfaceMarkedGas_actualVertical_diagonal_retained_row_reverse M a d K L Q hQ hlen
    have hj := (thirdStagePieces_rows (sosPhysicalImageReference_monotone M)
      (referenceGraph (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)) hJ rfl).1
    have hq := (thirdStagePieces_rows hψ (referenceGraph ψ hψ) hQ rfl).1
    rw [ht] at hq
    have he := sosSmallLocality_projectedTube_eq_of_tileImage_eq φ J Q R hj hq
      (by simpa only [projectedPieceTiles] using heq)
    exact ⟨J, ⟨⟨_, hJ⟩, rfl⟩, hJlen, heq, by rw [ht]; exact he⟩

end
end TiltedIsing.Impl.Interface
