-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyRowOrigins

/-! # Representative-independent third-stage slots

The third-stage wall index depends on the two adjacent quotient columns
(the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]). Its validity can be tested using any lift of the first
column, rather than the independently chosen slot representative.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- A quotient slot's neighboring slot is independent of its planar representative. -/
theorem thirdSlot_neighbor_eq_of_mk_eq
    {n Θ₁ Θ₂ : ℕ+} (x y : Square) (w : Fin 2)
    (h : (QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂) = QuotientAddGroup.mk y) :
    (QuotientAddGroup.mk (verticalNeighbor x w) : VSlot n Θ₁ Θ₂) =
      QuotientAddGroup.mk (verticalNeighbor y w) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have hxy := QuotientAddGroup.eq_iff_sub_mem.mp h
  have heq : verticalNeighbor x w - verticalNeighbor y w = x - y := by
    fin_cases w <;> (ext <;> simp [verticalNeighbor])
  rw [heq]
  exact hxy

/-- Validity of a third-stage index can be checked at any lift of its slot. -/
theorem thirdValid_iff_of_slot_lift
    {n Θ₁ Θ₂ : ℕ+} (Sl : Finset (VSlot n Θ₁ Θ₂))
    (i : VSlot n Θ₁ Θ₂ × Fin 3) (x : Square)
    (hx : (QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂) = i.1) :
    ThirdValid Sl i ↔ i.1 ∈ Sl ∧ (i.2 = 0 ∨
      (QuotientAddGroup.mk (verticalNeighbor x (kindWall i.2)) : VSlot n Θ₁ Θ₂) ∈ Sl) := by
  have hrep : (QuotientAddGroup.mk (slotRep i.1) : VSlot n Θ₁ Θ₂) =
      QuotientAddGroup.mk x := (mk_slotRep i.1).trans hx.symm
  have hn := thirdSlot_neighbor_eq_of_mk_eq (slotRep i.1) x (kindWall i.2) hrep
  simp only [ThirdValid, hn]

/-- For an actual vertical defect, a lifted column and its neighbor determine
whether the corresponding third-stage wall index is valid. -/
theorem thirdValid_axisDefect_slot_iff
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (d : {d // d ∈ a.history.verticalDefects}) (x : Square) (k : Fin 3) :
    ThirdValid (axisDefectStackCoverSlots d.1)
        ((QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂), k) ↔
      (QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂) ∈ axisDefectStackCoverSlots d.1 ∧
        (k = 0 ∨ (QuotientAddGroup.mk (verticalNeighbor x (kindWall k)) :
          VSlot n Θ₁ Θ₂) ∈ axisDefectStackCoverSlots d.1) := by
  exact thirdValid_iff_of_slot_lift _ _ x rfl

end
end TiltedIsing.Impl.Interface
