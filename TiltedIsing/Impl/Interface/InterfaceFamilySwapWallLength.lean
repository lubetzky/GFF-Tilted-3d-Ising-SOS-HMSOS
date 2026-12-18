-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilySwapWallClass
public import TiltedIsing.Impl.Interface.InterfaceWallPeriod

/-! # Length of corresponding vertical walls

A wall and its representative at a quotient slot have the same length: both
project injectively to the same set of tiles (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Replacing a wall's base by the selected representative of its quotient
slot preserves its length. -/
theorem verticalWallRow_slotRep_length {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (hG : IsGraphConfiguration φ.1) (x : Square) (w : Fin 2) :
    (verticalWallRow φ.1 (slotRep (QuotientAddGroup.mk x : VSlot n a b)) w).length =
      (verticalWallRow φ.1 x w).length := by
  calc
    _ = (projectedPieceTiles n a b (.inr (verticalWallRow φ.1
        (slotRep (QuotientAddGroup.mk x : VSlot n a b)) w))).card :=
      (sosSmallLocality_projectedRow_card _
        (verticalWallRow_injective φ hφ hG _ _)).symm
    _ = (projectedPieceTiles n a b (.inr (verticalWallRow φ.1 x w))).card :=
      congrArg Finset.card (projectedVerticalWall_slotRep φ hφ hG x w)
    _ = _ := sosSmallLocality_projectedRow_card _ (verticalWallRow_injective φ hφ hG x w)

/-- Equal planar walls give equal lengths for their quotient-slot representatives. -/
theorem verticalWallRow_slotRep_length_eq_of_planarWall_eq
    {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (hG : IsGraphConfiguration φ.1) (hG' : IsGraphConfiguration ψ.1)
    (x : Square) (w : Fin 2)
    (heq : verticalWallRow φ.1 x w = verticalWallRow ψ.1 x w) :
    (verticalWallRow φ.1 (slotRep (QuotientAddGroup.mk x : VSlot n a b)) w).length =
      (verticalWallRow ψ.1 (slotRep (QuotientAddGroup.mk x : VSlot n' a' b')) w).length := by
  rw [verticalWallRow_slotRep_length φ hφ hG, verticalWallRow_slotRep_length ψ hψ hG', heq]

/-- A valid copied wall has the same length at the two actual quotient slots. -/
theorem interfaceCopyHistory_swap_vertical_wall_length
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (hG : IsGraphConfiguration φ.1) (hG' : IsGraphConfiguration ψ.1)
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (P : Set OrientedReferenceFace)
    (hψP : P ⊆ orientedReferenceFaces (planarHistory_reference ψ hψ).spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (e : ↥H.vertical) (x : Square) (k : Fin 3) (hk : k ≠ 0)
    (hv : ∀ z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square), ∀ y,
      sqStarDist z y ≤ 2 → y ∈ ch.V 2) :
    ∃ d ∈ (interfaceCopyHistory ch H hlow hvert).verticalDefects,
      ThirdValid (axisDefectStackCoverSlots d) ((QuotientAddGroup.mk x : VSlot n a b), k) →
      (verticalWallRow φ.1 (slotRep (QuotientAddGroup.mk x : VSlot n a b)) (kindWall k)).length =
        (verticalWallRow ψ.1 (slotRep (QuotientAddGroup.mk x : VSlot n' a' b')) (kindWall k)).length := by
  obtain ⟨d, hd, heq⟩ := interfaceCopyHistory_swap_vertical_planarWall ch H P hψP hD
    hlow hvert e x k hk hv
  exact ⟨d, hd, fun hi => verticalWallRow_slotRep_length_eq_of_planarWall_eq
    φ hφ ψ hψ hG hG' x (kindWall k) (heq hi)⟩

end
end TiltedIsing.Impl.Interface
