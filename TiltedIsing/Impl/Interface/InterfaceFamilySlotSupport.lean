-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilySlotValidity

/-! # Third-stage slots from the lifted support

The slots of a vertical defect are the radius-two neighborhood of its lifted
support (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]). This gives a finite local test for validity of a
third-stage wall, including walls consisting of a single tile.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- A defect slot is present exactly when its planar representative is within
star distance two of a lifted support square. -/
theorem axisDefect_slot_iff_exists_support
    {n Θ₁ Θ₂ : ℕ+} {S : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 S) (hne : d.support.Nonempty) (x : Square) :
    (QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂) ∈ axisDefectStackCoverSlots d ↔
      ∃ y ∈ axisSupportLift 2 d.support, sqStarDist x y ≤ 2 := by
  have hnonempty : (axisSupportLift 2 d.support).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨y, hy⟩ := Quotient.exists_rep q
    refine ⟨y, ?_⟩
    change (QuotientAddGroup.mk y : VSlot n Θ₁ Θ₂) ∈ d.support
    simpa only [hy] using hq
  have heq := nbhd2_axisSupportLift_eq_slotRegion d hne
  have hslot : ((QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂) ∈
      axisDefectStackCoverSlots d) ↔ x ∈ nbhd2 (axisSupportLift 2 d.support) := by
    rw [heq]
    rfl
  rw [hslot]
  constructor
  · exact nbhd2_exists_dist hnonempty
  · rintro ⟨y, hy, hdist⟩
    exact mem_nbhd2_of_sqStarDist_le hy hdist

/-- The validity test for an actual wall index is determined by the two
radius-two support neighborhoods at its endpoints. -/
theorem thirdValid_axisDefect_iff_exists_support
    {n Θ₁ Θ₂ : ℕ+} {S : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 S) (hne : d.support.Nonempty)
    (x : Square) (k : Fin 3) :
    ThirdValid (axisDefectStackCoverSlots d)
        ((QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂), k) ↔
      (∃ y ∈ axisSupportLift 2 d.support, sqStarDist x y ≤ 2) ∧
      (k = 0 ∨ ∃ y ∈ axisSupportLift 2 d.support,
        sqStarDist (verticalNeighbor x (kindWall k)) y ≤ 2) := by
  rw [thirdValid_iff_of_slot_lift _ _ x rfl,
    axisDefect_slot_iff_exists_support d hne x,
    axisDefect_slot_iff_exists_support d hne (verticalNeighbor x (kindWall k))]

/-- Agreement of the lifted supports in the radius-two neighborhood of a
column preserves the actual slot decision across periods. -/
theorem axisDefect_slot_iff_of_local_support_eq
    {n Θ₁ Θ₂ n' Θ₁' Θ₂' : ℕ+} {S T : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 S)
    (e : AxisTorusDefect n' Θ₁' Θ₂' 2 T)
    (hd : d.support.Nonempty) (he : e.support.Nonempty) (x : Square)
    (h : ∀ y, sqStarDist x y ≤ 2 →
      (y ∈ axisSupportLift 2 d.support ↔ y ∈ axisSupportLift 2 e.support)) :
    (QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂) ∈ axisDefectStackCoverSlots d ↔
      (QuotientAddGroup.mk x : VSlot n' Θ₁' Θ₂') ∈ axisDefectStackCoverSlots e := by
  rw [axisDefect_slot_iff_exists_support d hd x,
    axisDefect_slot_iff_exists_support e he x]
  constructor <;> rintro ⟨y, hy, hdist⟩
  · exact ⟨y, (h y hdist).mp hy, hdist⟩
  · exact ⟨y, (h y hdist).mpr hy, hdist⟩

/-- Local agreement at both endpoints transports an actual third-stage wall
index between the two periods. -/
theorem thirdValid_axisDefect_iff_of_local_support_eq
    {n Θ₁ Θ₂ n' Θ₁' Θ₂' : ℕ+} {S T : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 S)
    (e : AxisTorusDefect n' Θ₁' Θ₂' 2 T)
    (hd : d.support.Nonempty) (he : e.support.Nonempty) (x : Square) (k : Fin 3)
    (h : ∀ z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square), ∀ y,
      sqStarDist z y ≤ 2 →
        (y ∈ axisSupportLift 2 d.support ↔ y ∈ axisSupportLift 2 e.support)) :
    ThirdValid (axisDefectStackCoverSlots d)
        ((QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂), k) ↔
      ThirdValid (axisDefectStackCoverSlots e)
        ((QuotientAddGroup.mk x : VSlot n' Θ₁' Θ₂'), k) := by
  rw [thirdValid_iff_of_slot_lift _ _ x rfl,
    thirdValid_iff_of_slot_lift _ _ x rfl,
    axisDefect_slot_iff_of_local_support_eq d e hd he x (h x (by simp)),
    axisDefect_slot_iff_of_local_support_eq d e hd he _ (h _ (by simp))]

end
end TiltedIsing.Impl.Interface
