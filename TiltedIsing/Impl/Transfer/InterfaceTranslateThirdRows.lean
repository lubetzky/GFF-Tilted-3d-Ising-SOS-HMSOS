-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessClassExistence

/-! # Translation of third-stage rows at all nonnegative cutoffs -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance thirdRowsTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- A third-stage row has a translated row with the same class and projected tiles. -/
theorem interfaceThird_row_forward
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u : Cube) (S : Finset (VSlot n a b)) (J : StraightRow)
    (hp : .inr J ∈ thirdStagePieces φ.1 S) :
    ∃ K, .inr K ∈ thirdStagePieces (physicalInterfaceCubeTranslate u φ.1)
        (S.image (fun s => s + QuotientAddGroup.mk (axisPlanePoint 2 u))) ∧
      projectedPieceTiles n a b (.inr K) = (projectedPieceTiles n a b (.inr J)).image
        (periodicTileShift n a b (diagProj u)) ∧ rowClass K = rowClass J := by
  obtain ⟨i, hi, hJ⟩ := (mem_thirdStagePieces_iff _ _ _).mp hp
  have hk : i.2 ≠ 0 := by
    intro hz
    simp [thirdPieceOf, hz] at hJ
  let j : VSlot n a b × Fin 3 := (i.1 + QuotientAddGroup.mk (axisPlanePoint 2 u), i.2)
  let K := verticalWallRow (physicalInterfaceCubeTranslate u φ.1) (slotRep j.1) (kindWall i.2)
  have hK : thirdPieceOf (physicalInterfaceCubeTranslate u φ.1) j = .inr K := by
    simp [thirdPieceOf, j, hk, K]
  refine ⟨K, (mem_thirdStagePieces_iff _ _ _).mpr ⟨j, ?_, hK⟩, ?_, ?_⟩
  · exact (interfaceThirdValid_translate S (axisPlanePoint 2 u) i).mpr hi
  · have hh := interfaceThird_piece_projected_translate φ hm he u i
    rw [hJ, hK] at hh
    ext x
    simpa only [Finset.mem_image] using
      Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => x ∈ F) hh)
  · exact interfaceThirdPiece_rowClass φ.1 (physicalInterfaceCubeTranslate u φ.1)
      i.1 j.1 i.2 J K hJ hK

/-- Every translated third-stage row has a class-preserving original row. -/
theorem interfaceThird_row_backward
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u : Cube) (S : Finset (VSlot n a b)) (K : StraightRow)
    (hq : .inr K ∈ thirdStagePieces (physicalInterfaceCubeTranslate u φ.1)
      (S.image (fun s => s + QuotientAddGroup.mk (axisPlanePoint 2 u)))) :
    ∃ J, .inr J ∈ thirdStagePieces φ.1 S ∧
      projectedPieceTiles n a b (.inr K) = (projectedPieceTiles n a b (.inr J)).image
        (periodicTileShift n a b (diagProj u)) ∧ rowClass K = rowClass J := by
  obtain ⟨⟨s, k⟩, hi, hK⟩ := (mem_thirdStagePieces_iff _ _ _).mp hq
  have hk : k ≠ 0 := by
    intro hz
    simp [thirdPieceOf, hz] at hK
  let i : VSlot n a b × Fin 3 := (s - QuotientAddGroup.mk (axisPlanePoint 2 u), k)
  have his : i.1 + QuotientAddGroup.mk (axisPlanePoint 2 u) = s := sub_add_cancel _ _
  have hi' : ThirdValid S i := by
    apply (interfaceThirdValid_translate S (axisPlanePoint 2 u) i).mp
    simpa [his, i] using hi
  let J := verticalWallRow φ.1 (slotRep i.1) (kindWall k)
  have hJ : thirdPieceOf φ.1 i = .inr J := by simp [thirdPieceOf, i, hk, J]
  refine ⟨J, (mem_thirdStagePieces_iff _ _ _).mpr ⟨i, hi', hJ⟩, ?_, ?_⟩
  · have hh := interfaceThird_piece_projected_translate φ hm he u i
    have hh' : thirdPieceOf (physicalInterfaceCubeTranslate u φ.1)
        (i.1 + QuotientAddGroup.mk (axisPlanePoint 2 u), i.2) = .inr K := by
      simpa [his, i] using hK
    rw [hJ, hh'] at hh
    ext x
    simpa only [Finset.mem_image] using
      Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => x ∈ F) hh)
  · exact interfaceThirdPiece_rowClass φ.1 (physicalInterfaceCubeTranslate u φ.1)
      i.1 s k J K hJ hK

/-- A vertical-defect row has a class-preserving translated row. -/
theorem interfaceThirdDefect_row_forward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    {σ σ' : Cube → Bool} (hσ : σ' = physicalInterfaceCubeTranslate u σ)
    (d : AxisTorusDefect n a b 2 σ) (hne : d.support.Nonempty) (J : StraightRow)
    (hp : .inr J ∈ thirdStagePieces φ.1 (axisDefectStackCoverSlots d)) :
    ∃ K, .inr K ∈ thirdStagePieces φ'.1 (axisDefectStackCoverSlots (interfaceTranslateAxisDefect u hσ d)) ∧
      projectedPieceTiles n a b (.inr K) = (projectedPieceTiles n a b (.inr J)).image
        (periodicTileShift n a b (diagProj u)) ∧ rowClass K = rowClass J := by
  rw [interfaceThirdDefect_slots_translate u hσ d hne, h]
  exact interfaceThird_row_forward φ hm he u _ J hp

/-- A translated vertical-defect row has a class-preserving original row. -/
theorem interfaceThirdDefect_row_backward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    {σ σ' : Cube → Bool} (hσ : σ' = physicalInterfaceCubeTranslate u σ)
    (d : AxisTorusDefect n a b 2 σ) (hne : d.support.Nonempty) (K : StraightRow)
    (hq : .inr K ∈ thirdStagePieces φ'.1 (axisDefectStackCoverSlots (interfaceTranslateAxisDefect u hσ d))) :
    ∃ J, .inr J ∈ thirdStagePieces φ.1 (axisDefectStackCoverSlots d) ∧
      projectedPieceTiles n a b (.inr K) = (projectedPieceTiles n a b (.inr J)).image
        (periodicTileShift n a b (diagProj u)) ∧ rowClass K = rowClass J := by
  apply interfaceThird_row_backward φ hm he u (axisDefectStackCoverSlots d) K
  simpa only [interfaceThirdDefect_slots_translate u hσ d hne, h] using hq

end
end TiltedIsing.Impl.Transfer
