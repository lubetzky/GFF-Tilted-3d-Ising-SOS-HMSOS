-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilySwapWall
public import TiltedIsing.Impl.Interface.InterfaceFamilyRowOrigins
public import TiltedIsing.Impl.Interface.InterfaceVerticalRowLocality
public import TiltedIsing.Impl.Sos.ColumnCarrierPlanarComponentConfinement

/-! # Third-stage row classes across a planar swap

For corresponding copied vertical defects, a valid wall slot produces pieces
in both actual third-stage covers with the same row class, including walls of
length one (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]; §4 [`sec:model-grassmann`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Corresponding valid wall slots in the actual copied histories contribute
rows of the same class to their third-stage covers. -/
theorem interfaceCopyHistory_swap_vertical_wall_class
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces (planarHistory_reference ψ hψ).spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (hlow' : (interfacePlanarSwap_history H P hP hψP hD).lower.modificationWindow ⊆ ch'.W)
    (hvert' : ∀ d ∈ (interfacePlanarSwap_history H P hP hψP hD).vertical,
      ∀ c, c ∉ ch'.W → d.1.1 c = (interfacePlanarSwap_history H P hP hψP hD).lower.finalState.1 c)
    (e : ↥H.vertical) (x : Square) (k : Fin 3) (hk : k ≠ 0)
    (hv : ∀ z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square), ∀ y,
      sqStarDist z y ≤ 2 → y ∈ ch.V 2 ∩ ch'.V 2) :
    ∃ d ∈ (interfaceCopyHistory ch H hlow hvert).verticalDefects,
    ∃ d' ∈ (interfaceCopyHistory ch' (interfacePlanarSwap_history H P hP hψP hD)
        hlow' hvert').verticalDefects,
      let i := ((QuotientAddGroup.mk x : VSlot n a b), k)
      let i' := ((QuotientAddGroup.mk x : VSlot n' a' b'), k)
      (ThirdValid (axisDefectStackCoverSlots d) i ↔
        ThirdValid (axisDefectStackCoverSlots d') i') ∧
      (ThirdValid (axisDefectStackCoverSlots d) i →
        Sum.inr (verticalWallRow φ.1 (slotRep i.1) (kindWall k)) ∈
          thirdStagePieces φ.1 (axisDefectStackCoverSlots d) ∧
        Sum.inr (verticalWallRow ψ.1 (slotRep i'.1) (kindWall k)) ∈
          thirdStagePieces ψ.1 (axisDefectStackCoverSlots d') ∧
        rowClass (verticalWallRow φ.1 (slotRep i.1) (kindWall k)) =
          rowClass (verticalWallRow ψ.1 (slotRep i'.1) (kindWall k))) := by
  obtain ⟨d, hd, d', hd', hw⟩ :=
    interfaceCopyHistory_swap_vertical_wall ch ch' H P hP hψP hD hlow hvert hlow' hvert' e x k hv
  refine ⟨d, hd, d', hd', hw, ?_⟩
  intro hi
  refine ⟨(mem_thirdStagePieces_iff _ _ _).mpr ⟨_, hi, ?_⟩,
    (mem_thirdStagePieces_iff _ _ _).mpr ⟨_, hw.mp hi, ?_⟩, ?_⟩
  · simp [thirdPieceOf, hk]
  · simp [thirdPieceOf, hk]
  · simp [rowClass, verticalWallRow]

/-- A matched valid vertical wall contributes rows of the same class to the
actual family covers whenever the copied histories are members of those families. -/
theorem familyPieces_swap_vertical_wall_class
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces (planarHistory_reference ψ hψ).spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (hlow' : (interfacePlanarSwap_history H P hP hψP hD).lower.modificationWindow ⊆ ch'.W)
    (hvert' : ∀ d ∈ (interfacePlanarSwap_history H P hP hψP hD).vertical,
      ∀ c, c ∉ ch'.W → d.1.1 c = (interfacePlanarSwap_history H P hP hψP hD).lower.finalState.1 c)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (hz : z ∈ B)
    (z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ) (hz' : z' ∈ B')
    (hH : z.history = interfaceCopyHistory ch H hlow hvert)
    (hH' : z'.history = interfaceCopyHistory ch' (interfacePlanarSwap_history H P hP hψP hD)
      hlow' hvert')
    (e : ↥H.vertical) (x : Square) (k : Fin 3) (hk : k ≠ 0)
    (hv : ∀ z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square), ∀ y,
      sqStarDist z y ≤ 2 → y ∈ ch.V 2 ∩ ch'.V 2) :
    ∃ d ∈ (interfaceCopyHistory ch H hlow hvert).verticalDefects,
    ∃ d' ∈ (interfaceCopyHistory ch' (interfacePlanarSwap_history H P hP hψP hD)
        hlow' hvert').verticalDefects,
      let i := ((QuotientAddGroup.mk x : VSlot n a b), k)
      let i' := ((QuotientAddGroup.mk x : VSlot n' a' b'), k)
      (ThirdValid (axisDefectStackCoverSlots d) i ↔
        ThirdValid (axisDefectStackCoverSlots d') i') ∧
      (ThirdValid (axisDefectStackCoverSlots d) i →
        Sum.inr (verticalWallRow φ.1 (slotRep i.1) (kindWall k)) ∈ familyPieces B ∧
        Sum.inr (verticalWallRow ψ.1 (slotRep i'.1) (kindWall k)) ∈ familyPieces B' ∧
        rowClass (verticalWallRow φ.1 (slotRep i.1) (kindWall k)) =
          rowClass (verticalWallRow ψ.1 (slotRep i'.1) (kindWall k))) := by
  obtain ⟨d, hd, d', hd', hw, hc⟩ :=
    interfaceCopyHistory_swap_vertical_wall_class ch ch' H P hP hψP hD hlow hvert hlow' hvert'
      e x k hk hv
  refine ⟨d, hd, d', hd', hw, ?_⟩
  intro hi
  obtain ⟨_, _, hc⟩ := hc hi
  refine ⟨?_, ?_, hc⟩
  · rw [familyPieces_row_origins]
    refine ⟨z, hz, Or.inr ?_⟩
    rw [hH]
    exact ⟨d, hd, _, hi, hk, rfl⟩
  · rw [familyPieces_row_origins]
    refine ⟨z', hz', Or.inr ?_⟩
    rw [hH']
    exact ⟨d', hd', _, hw.mp hi, hk, rfl⟩

/-- A valid copied wall also has the same planar representative over the
common slot: the common footprint fixes both reference columns. -/
theorem interfaceCopyHistory_swap_vertical_planarWall
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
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
      verticalWallRow φ.1 x (kindWall k) = verticalWallRow ψ.1 x (kindWall k) := by
  obtain ⟨d, hd, hw⟩ := interfaceCopyHistory_vertical_wall ch H hlow hvert e.1 e.2 x k hv
  refine ⟨d, hd, ?_⟩
  intro hi
  obtain ⟨⟨y, hy, hxy⟩, hfar⟩ := hw.mp hi
  obtain ⟨z, hz, hxz⟩ := hfar.resolve_left hk
  have hx := mem_nbhd2_of_sqStarDist_le hy hxy
  have hx' := mem_nbhd2_of_sqStarDist_le hz hxz
  have hcommon := (hD e).trans hψP
  have heq := planarHistory_referenceEq_of_commonFootprint 2
    (planarHistory_reference φ hφ).spin (planarHistory_reference ψ hψ).spin
    (planarHistory_reference_orders _).2.2 (planarHistory_reference_orders _).2.2
    ((planarHistory_reference φ hφ).ends 2) ((planarHistory_reference ψ hψ).ends 2) _ hcommon
  apply verticalWallRow_eq_of_columnHeights_eq
  · apply SosFinitePlanarHistory.columnHeight_eq_of_column_eq
    intro l
    exact heq (x.1, x.2, l) hx
  · apply SosFinitePlanarHistory.columnHeight_eq_of_column_eq
    intro l
    exact heq ((verticalNeighbor x (kindWall k)).1, (verticalNeighbor x (kindWall k)).2, l) hx'

/-- A valid wall of a copied history occurs in its actual family cover and
has the same planar wall over the corresponding slot after the swap. -/
theorem familyPieces_swap_vertical_planarWall
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (P : Set OrientedReferenceFace)
    (hψP : P ⊆ orientedReferenceFaces (planarHistory_reference ψ hψ).spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (hz : z ∈ B)
    (hH : z.history = interfaceCopyHistory ch H hlow hvert)
    (e : ↥H.vertical) (x : Square) (k : Fin 3) (hk : k ≠ 0)
    (hv : ∀ z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square), ∀ y,
      sqStarDist z y ≤ 2 → y ∈ ch.V 2) :
    ∃ d ∈ (interfaceCopyHistory ch H hlow hvert).verticalDefects,
      ThirdValid (axisDefectStackCoverSlots d) ((QuotientAddGroup.mk x : VSlot n a b), k) →
      Sum.inr (verticalWallRow φ.1 (slotRep (QuotientAddGroup.mk x : VSlot n a b)) (kindWall k)) ∈
          familyPieces B ∧
        verticalWallRow φ.1 x (kindWall k) = verticalWallRow ψ.1 x (kindWall k) := by
  obtain ⟨d, hd, hw⟩ := interfaceCopyHistory_swap_vertical_planarWall ch H P hψP hD
    hlow hvert e x k hk hv
  refine ⟨d, hd, fun hi => ⟨?_, hw hi⟩⟩
  rw [familyPieces_row_origins]
  refine ⟨z, hz, Or.inr ?_⟩
  rw [hH]
  exact ⟨d, hd, _, hi, hk, rfl⟩

end
end TiltedIsing.Impl.Interface
