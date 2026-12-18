-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilySwapWallLength
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicOrbits

/-! # Recovering actual third-stage wall slots from planar support

The radius-two slot construction commutes with projecting the support.
A valid wall then lifts with both of its actual neighboring slots, using
injectivity on the radius-two neighborhood and its adjacent slots
(the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The actual quotient slots are exactly the image of the lifted radius-two
neighborhood, independent of the selected support representatives. -/
theorem verticalSlots_eq_image_of_support
    {n a b : ℕ+} {σ : Cube → Bool} (d : AxisTorusDefect n a b 2 σ)
    (hd : d.support.Nonempty) (D : Set Square)
    (hD : d.support = (QuotientAddGroup.mk : Square → VSlot n a b) '' D) :
    (axisDefectStackCoverSlots d : Set _) =
      (QuotientAddGroup.mk : Square → VSlot n a b) '' nbhd2 D := by
  ext q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  change (QuotientAddGroup.mk x : VSlot n a b) ∈ axisDefectStackCoverSlots d ↔ _
  rw [axisDefect_slot_iff_exists_support d hd x]
  constructor
  · rintro ⟨y, hy, hxy⟩
    change (QuotientAddGroup.mk y : VSlot n a b) ∈ d.support at hy
    rw [hD] at hy
    obtain ⟨w, hw, hwq⟩ := hy
    let p := w - y
    have hwp : y + p = w := by dsimp [p]; abel
    refine ⟨x + p, mem_nbhd2_of_sqStarDist_le hw ?_, ?_⟩
    · rw [← hwp, planarHistory_sqStarDist_add]
      exact hxy
    · let mk : Square →+ VSlot n a b := QuotientAddGroup.mk' _
      change mk w = mk y at hwq
      change mk (x + (w - y)) = mk x
      rw [map_add, map_sub, hwq, sub_self, add_zero]
  · rintro ⟨x', hx', hxq⟩
    have hDn : D.Nonempty := by
      obtain ⟨q, hq⟩ := hd
      rw [hD] at hq
      exact ⟨_, hq.choose_spec.1⟩
    obtain ⟨y, hy, hyx⟩ := nbhd2_exists_dist hDn hx'
    let p := x - x'
    have hxp : x' + p = x := by dsimp [p]; abel
    refine ⟨y + p, ?_, ?_⟩
    · change (QuotientAddGroup.mk (y + p) : VSlot n a b) ∈ d.support
      rw [hD]
      refine ⟨y, hy, ?_⟩
      let mk : Square →+ VSlot n a b := QuotientAddGroup.mk' _
      change mk x' = mk x at hxq
      change mk y = mk (y + (x - x'))
      rw [map_add, map_sub, hxq, sub_self, add_zero]
    · rw [← hxp, planarHistory_sqStarDist_add]
      exact hyx

/-- A vertical wall of the quotient cover lifts to two neighboring slots
of the planar radius-two neighborhood of the actual support. -/
theorem thirdValid_exists_lift_of_support
    {n a b : ℕ+} {σ : Cube → Bool} (d : AxisTorusDefect n a b 2 σ)
    (hd : d.support.Nonempty) (D V : Set Square)
    (hD : d.support = (QuotientAddGroup.mk : Square → VSlot n a b) '' D)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → VSlot n a b) V)
    (hbuffer : ∀ x ∈ nbhd2 D, x ∈ V ∧ ∀ w : Fin 2, verticalNeighbor x w ∈ V)
    (i : VSlot n a b × Fin 3) (hk : i.2 ≠ 0)
    (hi : ThirdValid (axisDefectStackCoverSlots d) i) :
    ∃ x ∈ nbhd2 D, (QuotientAddGroup.mk x : VSlot n a b) = i.1 ∧
      verticalNeighbor x (kindWall i.2) ∈ nbhd2 D := by
  have himage := verticalSlots_eq_image_of_support d hd D hD
  have hx : i.1 ∈ (QuotientAddGroup.mk : Square → VSlot n a b) '' nbhd2 D := by
    rw [← himage]
    exact hi.1
  obtain ⟨x, hx, hq⟩ := hx
  have hnext := (((thirdValid_iff_of_slot_lift _ _ x hq).mp hi).2).resolve_left hk
  have hnext' : (QuotientAddGroup.mk (verticalNeighbor x (kindWall i.2)) : VSlot n a b)
      ∈ (QuotientAddGroup.mk : Square → VSlot n a b) '' nbhd2 D := by
    rw [← himage]
    exact hnext
  obtain ⟨y, hy, he⟩ := hnext'
  have hyx := hV (hbuffer y hy).1 ((hbuffer x hx).2 _) he
  exact ⟨x, hx, hq, hyx ▸ hy⟩

/-- Each actual member of the copied vertical family has a planar preimage
whose support projects onto that member's quotient support. -/
theorem interfaceCopyHistory_vertical_member_support
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ e ∈ H.vertical, ∀ c, c ∉ ch.W → e.1.1 c = H.lower.finalState.1 c)
    (d : ↥(interfaceCopyHistory ch H hlow hvert).verticalDefects) :
    ∃ e : ↥H.vertical, d.1.support =
      (QuotientAddGroup.mk : Square → VSlot n a b) ''
        axisDefectSupport 2 e.1.1.1 H.lower.finalState.1 := by
  obtain ⟨e, he, hd⟩ := (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube)
    ch.T ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2)
    (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
    (interfaceLocalVerticalFamily ch H hlow hvert) d.1).mp d.2
  obtain ⟨v, hv, rfl⟩ := (mem_interfaceLocalVerticalFamily ch H hlow hvert e).mp he
  refine ⟨⟨v, hv⟩, ?_⟩
  rw [← hd, interfaceCopyVerticalDefect_support]
  rfl

/-- Each actual planar member gives a copied vertical defect with its
projected support. -/
theorem interfaceCopyHistory_vertical_exists_member_support
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ e ∈ H.vertical, ∀ c, c ∉ ch.W → e.1.1 c = H.lower.finalState.1 c)
    (e : ↥H.vertical) :
    ∃ d : ↥(interfaceCopyHistory ch H hlow hvert).verticalDefects, d.1.support =
      (QuotientAddGroup.mk : Square → VSlot n a b) ''
        axisDefectSupport 2 e.1.1.1 H.lower.finalState.1 := by
  let v := interfaceLocalVerticalOf ch H hlow hvert e.1 e.2
  let d := interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
    ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
    (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow) v
  have hd : d ∈ (interfaceCopyHistory ch H hlow hvert).verticalDefects :=
    (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
      ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
      (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
      (interfaceLocalVerticalFamily ch H hlow hvert) d).mpr
      ⟨v, (mem_interfaceLocalVerticalFamily ch H hlow hvert v).mpr ⟨e.1, e.2, rfl⟩, rfl⟩
  exact ⟨⟨d, hd⟩, interfaceCopyVerticalDefect_support φ hφ (ch.W : Set Cube) ch.T
    ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2)
    (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow) v⟩

/-- Every actual copied vertical wall can be read at an unquotiented planar
slot with both endpoints in the radius-two support neighborhood. -/
theorem interfaceCopyHistory_vertical_slot_exists_lift_of_buffer
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ e ∈ H.vertical, ∀ c, c ∉ ch.W → e.1.1 c = H.lower.finalState.1 c)
    (d : ↥(interfaceCopyHistory ch H hlow hvert).verticalDefects)
    (hbuffer : ∀ e : ↥H.vertical, ∀ x ∈ nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1),
      x ∈ ch.V 2 ∧ ∀ w : Fin 2, verticalNeighbor x w ∈ ch.V 2)
    (i : VSlot n a b × Fin 3) (hk : i.2 ≠ 0)
    (hi : ThirdValid (axisDefectStackCoverSlots d.1) i) :
    ∃ e : ↥H.vertical, ∃ x ∈ nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1),
      (QuotientAddGroup.mk x : VSlot n a b) = i.1 ∧
      verticalNeighbor x (kindWall i.2) ∈ nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1) := by
  obtain ⟨e, he⟩ := interfaceCopyHistory_vertical_member_support ch H hlow hvert d
  exact ⟨e, thirdValid_exists_lift_of_support d.1
    ((interfaceCopyHistory ch H hlow hvert).verticalNonempty d.1 d.2) _ (ch.V 2)
    he (ch.transverse_inj 2) (hbuffer e) i hk hi⟩

end
end TiltedIsing.Impl.Interface
