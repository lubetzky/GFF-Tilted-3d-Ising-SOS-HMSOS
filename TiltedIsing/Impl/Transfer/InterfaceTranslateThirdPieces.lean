-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateExtraPieces
public import TiltedIsing.Impl.Interface.InterfaceThirdStageDefects

/-! # Translation of the projected third-stage cover -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Translating slot classes translates their full planar preimage. -/
theorem interfaceThirdSlotRegion_translate
    {n a b : ℕ+} (u : Cube) (S : Finset (VSlot n a b)) (x : Square) :
    x ∈ thirdSlotRegion (S.image (fun q => q + QuotientAddGroup.mk (axisPlanePoint 2 u))) ↔
      x - axisPlanePoint 2 u ∈ thirdSlotRegion S := by
  change (QuotientAddGroup.mk x : VSlot n a b) ∈ S.image _ ↔
    (QuotientAddGroup.mk (x - axisPlanePoint 2 u) : VSlot n a b) ∈ S
  rw [QuotientAddGroup.mk_sub]
  constructor
  · rintro h
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp h
    rw [← he, add_sub_cancel_right]
    exact hq
  · intro h
    refine Finset.mem_image.mpr ⟨_, h, ?_⟩
    exact sub_add_cancel _ _

/-- The slot regions of a vertical defect and its translate correspond. -/
theorem interfaceThirdDefect_slotRegion_translate
    {n a b : ℕ+} {σ σ' : Cube → Bool} (u : Cube)
    (h : σ' = physicalInterfaceCubeTranslate u σ)
    (d : AxisTorusDefect n a b 2 σ) (hne : d.support.Nonempty) (x : Square) :
    x ∈ thirdSlotRegion (axisDefectStackCoverSlots (interfaceTranslateAxisDefect u h d)) ↔
      x - axisPlanePoint 2 u ∈ thirdSlotRegion (axisDefectStackCoverSlots d) := by
  have hne' : (interfaceTranslateAxisDefect u h d).support.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    refine ⟨q + QuotientAddGroup.mk (axisPlanePoint 2 u), ?_⟩
    simpa [interfaceAxisSupportTranslate] using hq
  rw [← nbhd2_axisSupportLift_eq_slotRegion _ hne',
    ← nbhd2_axisSupportLift_eq_slotRegion _ hne]
  exact nbhd2_axisSupportLift_translate 2 u d.support x

/-- The union of the projected third-stage pieces is covariant when the slot regions translate.
This does not identify the individual rows of the two covers. -/
theorem interfaceThirdPieces_union_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    (hφ : IsMonotoneSurface φ.1) (hG : IsGraphConfiguration φ.1)
    (hφ' : IsMonotoneSurface φ'.1) (hG' : IsGraphConfiguration φ'.1)
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (S S' : Finset (VSlot n a b))
    (hS : ∀ x, x ∈ thirdSlotRegion S' ↔ x - axisPlanePoint 2 u ∈ thirdSlotRegion S) :
    (⋃ p ∈ thirdStagePieces φ'.1 S', (projectedPieceTiles n a b p : Set _)) =
      (periodicTileShift n a b (diagProj u)) ''
        (⋃ p ∈ thirdStagePieces φ.1 S, (projectedPieceTiles n a b p : Set _)) := by
  rw [← thirdStagePieces_tiles hφ' hG', ← thirdStagePieces_tiles hφ hG]
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨faceTile n a b (orientedFaceShift (-u) q), ⟨_, ?_, rfl⟩, ?_⟩
    · exact (axisReferenceFootprint_translate' 2 u φ.1 φ'.1 h _ _ hS q).mp hq
    · rw [← faceTile_shift]
      congr 1
      rcases q with ⟨⟨c, i⟩, z⟩
      simp [orientedFaceShift]
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨orientedFaceShift u q, ?_, faceTile_shift n a b u q⟩
    apply (axisReferenceFootprint_translate' 2 u φ.1 φ'.1 h _ _ hS _).mpr
    simpa [orientedFaceShift] using hq

/-- The projected cover of a translated vertical defect has the translated union of tiles. -/
theorem interfaceThirdDefect_pieces_union_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    (hφ : IsMonotoneSurface φ.1) (hG : IsGraphConfiguration φ.1)
    (hφ' : IsMonotoneSurface φ'.1) (hG' : IsGraphConfiguration φ'.1)
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (d : AxisTorusDefect n a b 2 φ.1) (hne : d.support.Nonempty) :
    (⋃ p ∈ thirdStagePieces φ'.1 (axisDefectStackCoverSlots
      (interfaceTranslateAxisDefect u h d)), (projectedPieceTiles n a b p : Set _)) =
      (periodicTileShift n a b (diagProj u)) ''
        (⋃ p ∈ thirdStagePieces φ.1 (axisDefectStackCoverSlots d),
          (projectedPieceTiles n a b p : Set _)) := by
  exact interfaceThirdPieces_union_translate hφ hG hφ' hG' u h _ _
    (interfaceThirdDefect_slotRegion_translate u h d hne)

end
end TiltedIsing.Impl.Transfer
