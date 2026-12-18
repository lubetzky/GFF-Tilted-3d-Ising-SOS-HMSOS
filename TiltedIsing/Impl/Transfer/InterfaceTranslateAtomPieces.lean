-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateThirdHeights
public import TiltedIsing.Impl.Interface.InterfaceAtomCover

/-! # Translation of vertical atom-cover pieces -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Each vertical piece of an atom has a translated projected counterpart. -/
theorem interfaceAtomVerticalPieces_forward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ)
    {p : StackCoverPiece} (hp : p ∈ atomVerticalPieces G) :
    ∃ q ∈ atomVerticalPieces (interfaceAtomTr (hφ0' := hφ') u h G),
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  obtain ⟨d, _, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨q, hq, he⟩ := interfaceThirdDefect_pieces_forward hφ
    ((physicalFootprintReference φ hφ).ends 2) u h rfl d.1
    (G.history.verticalNonempty d.1 d.2) hp
  refine ⟨q, ?_, he⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨⟨interfaceTranslateAxisDefect u rfl d.1, ?_⟩, Finset.mem_attach _ _, hq⟩
  change interfaceTranslateAxisDefect u rfl d.1 ∈ interfaceTranslateDefectFamily u rfl G.history.verticalDefects
  exact Finset.mem_image.mpr ⟨d.1, d.2, rfl⟩

/-- Each translated vertical piece has an original projected counterpart. -/
theorem interfaceAtomVerticalPieces_backward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ)
    {q : StackCoverPiece} (hq : q ∈ atomVerticalPieces (interfaceAtomTr (hφ0' := hφ') u h G)) :
    ∃ p ∈ atomVerticalPieces G,
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  obtain ⟨d', _, hq⟩ := Finset.mem_biUnion.mp hq
  have hd' : d'.1 ∈ interfaceTranslateDefectFamily u rfl G.history.verticalDefects := d'.2
  obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hd'
  rw [← heq] at hq
  obtain ⟨p, hp, he⟩ := interfaceThirdDefect_pieces_backward hφ
    ((physicalFootprintReference φ hφ).ends 2) u h rfl d
    (G.history.verticalNonempty d hd) hq
  exact ⟨p, Finset.mem_biUnion.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, hp⟩, he⟩

end
end TiltedIsing.Impl.Transfer
