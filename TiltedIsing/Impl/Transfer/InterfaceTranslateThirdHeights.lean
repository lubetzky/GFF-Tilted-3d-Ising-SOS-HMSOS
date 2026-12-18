-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateThirdIndex
public import TiltedIsing.Impl.Transfer.InterfaceTranslateColumnHeight

/-! # Heights at translated third-stage representatives -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- A neighbour commutes with any horizontal translation. -/
theorem interfaceThird_neighbor_add (x u : Square) (j : Fin 2) :
    verticalNeighbor (x + u) j = verticalNeighbor x j + u := by
  fin_cases j <;> ext <;> simp [verticalNeighbor] <;> ring

/-- The heights at a translated column, followed by a physical period, shift by the
vertical components of both vectors. -/
theorem interfaceThird_height_add_period
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u γ : Cube) (hγ : γ ∈ physicalLattice n a b) (x : Square) :
    TiltedIsing.columnHeight (physicalInterfaceCubeTranslate u φ.1)
      (x + axisPlanePoint 2 u + axisPlanePoint 2 γ) =
        TiltedIsing.columnHeight φ.1 x + u.2.2 + γ.2.2 := by
  rw [interfaceColumnHeight_translate φ.1 he]
  have hx : ((x + axisPlanePoint 2 u + axisPlanePoint 2 γ).1 - u.1,
      (x + axisPlanePoint 2 u + axisPlanePoint 2 γ).2 - u.2.1) =
      (x.1 + γ.1, x.2 + γ.2.1) := by
    ext <;> simp [axisPlanePoint_two] <;> ring
  rw [hx, columnHeight_add_period φ.1 he γ
    (fun c => (physicalFootprintReference φ hm).periodic c γ hγ) x]
  ring

/-- Translation and physical periods preserve the length of every complete wall,
including walls of length zero. -/
theorem interfaceThird_wall_length_add_period
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u γ : Cube) (hγ : γ ∈ physicalLattice n a b) (x : Square) (j : Fin 2) :
    (verticalWallRow (physicalInterfaceCubeTranslate u φ.1)
      (x + axisPlanePoint 2 u + axisPlanePoint 2 γ) j).length =
        (verticalWallRow φ.1 x j).length := by
  have hn : verticalNeighbor (x + axisPlanePoint 2 u + axisPlanePoint 2 γ) j =
      verticalNeighbor x j + axisPlanePoint 2 u + axisPlanePoint 2 γ := by
    rw [interfaceThird_neighbor_add, interfaceThird_neighbor_add]
  simp only [verticalWallRow]
  rw [hn, interfaceThird_height_add_period φ hm he u γ hγ x,
    interfaceThird_height_add_period φ hm he u γ hγ (verticalNeighbor x j)]
  congr 1 <;> ring

/-- Corresponding chosen slot representatives carry walls of the same length. -/
theorem interfaceThird_wall_length_representative
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u : Cube) (s : VSlot n a b) (j : Fin 2) :
    (verticalWallRow (physicalInterfaceCubeTranslate u φ.1)
      (slotRep (s + QuotientAddGroup.mk (axisPlanePoint 2 u))) j).length =
        (verticalWallRow φ.1 (slotRep s) j).length := by
  obtain ⟨γ, hγ, hrep⟩ := interfaceThird_representative_period (axisPlanePoint 2 u) s
  have hx : slotRep (s + QuotientAddGroup.mk (axisPlanePoint 2 u)) =
      slotRep s + axisPlanePoint 2 u + axisPlanePoint 2 γ := by
    rw [hrep]
    abel
  rw [hx]
  exact interfaceThird_wall_length_add_period φ hm he u γ hγ (slotRep s) j

/-- A physical period acts trivially on every periodic tile code. -/
theorem interfaceThird_tile_period {n a b : ℕ+} (γ : Cube)
    (hγ : γ ∈ physicalLattice n a b) (t : PeriodicTile n a b) :
    periodicTileShift n a b (diagProj γ) t = t := by
  obtain ⟨q, rfl⟩ := hγ
  have hq : (QuotientAddGroup.mk (diagProj (physicalPeriods n a b q)) :
      HexCoord ⧸ diagonalLattice n a b) = 0 :=
    by
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk (0 : HexCoord)
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      simpa using (diagProj_physicalPeriods_mem (n := n) (Θ₁ := a) (Θ₂ := b) q)
  rcases t with ⟨⟨x, c⟩, i⟩
  simp [periodicTileShift, quotientHexShift, hq]

/-- A translated face has the same tile after any additional physical period. -/
theorem interfaceThird_face_shift_period {n a b : ℕ+} (u γ : Cube)
    (hγ : γ ∈ physicalLattice n a b) (q : OrientedReferenceFace) :
    faceTile n a b (orientedFaceShift γ (orientedFaceShift u q)) =
      periodicTileShift n a b (diagProj u) (faceTile n a b q) := by
  rw [faceTile_shift, interfaceThird_tile_period γ hγ, faceTile_shift]

/-- A wall level projects to the translated tile, even when the representative moves
by an additional physical period. -/
theorem interfaceThird_wall_tile_add_period
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u γ : Cube) (hγ : γ ∈ physicalLattice n a b) (x : Square) (j : Fin 2) (k : ℕ) :
    projectPeriodicTile n a b ((verticalWallRow (physicalInterfaceCubeTranslate u φ.1)
      (x + axisPlanePoint 2 u + axisPlanePoint 2 γ) j).tile k) =
      periodicTileShift n a b (diagProj u)
        (projectPeriodicTile n a b ((verticalWallRow φ.1 x j).tile k)) := by
  rw [verticalWallRow_tile, verticalWallRow_tile,
    interfaceThird_height_add_period φ hm he u γ hγ x]
  let q : OrientedReferenceFace :=
    (((x.1, x.2, TiltedIsing.columnHeight φ.1 x - 1 - k), verticalWallNormal j), true)
  have hface := interfaceThird_face_shift_period (n := n) (a := a) (b := b) u γ hγ q
  convert hface using 1 <;> simp [q, faceTile, orientedFaceShift, axisPlanePoint_two] <;>
    congr 2 <;> ext <;> simp <;> ring

/-- The entire projected wall, including the empty wall, is transported. -/
theorem interfaceThird_wall_projected_add_period
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u γ : Cube) (hγ : γ ∈ physicalLattice n a b) (x : Square) (j : Fin 2) :
    projectedPieceTiles n a b (.inr (verticalWallRow (physicalInterfaceCubeTranslate u φ.1)
      (x + axisPlanePoint 2 u + axisPlanePoint 2 γ) j)) =
      (projectedPieceTiles n a b (.inr (verticalWallRow φ.1 x j))).image
        (periodicTileShift n a b (diagProj u)) := by
  classical
  simp only [projectedPieceTiles, StraightRow.tiles, Finset.image_image]
  rw [interfaceThird_wall_length_add_period φ hm he u γ hγ x j]
  ext t
  simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (interfaceThird_wall_tile_add_period φ hm he u γ hγ x j k).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, interfaceThird_wall_tile_add_period φ hm he u γ hγ x j k⟩

/-- The projected dot is transported through translation and a physical period. -/
theorem interfaceThird_dot_projected_add_period
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u γ : Cube) (hγ : γ ∈ physicalLattice n a b) (x : Square) :
    projectedPieceTiles n a b (.inl (verticalDotEdge (physicalInterfaceCubeTranslate u φ.1)
      (x + axisPlanePoint 2 u + axisPlanePoint 2 γ))) =
      (projectedPieceTiles n a b (.inl (verticalDotEdge φ.1 x))).image
        (periodicTileShift n a b (diagProj u)) := by
  simp only [projectedPieceTiles, Finset.image_singleton, verticalDotEdge]
  congr 1
  rw [interfaceThird_height_add_period φ hm he u γ hγ x]
  let q : OrientedReferenceFace :=
    (((x.1, x.2, TiltedIsing.columnHeight φ.1 x - 1), 2), true)
  have hface := interfaceThird_face_shift_period (n := n) (a := a) (b := b) u γ hγ q
  convert hface using 1 <;> simp [q, faceTile, orientedFaceShift, axisPlanePoint_two] <;>
    congr 2 <;> ext <;> simp <;> ring

/-- Each third-stage piece at a translated index has the translated projected tiles. -/
theorem interfaceThird_piece_projected_translate
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u : Cube) (i : VSlot n a b × Fin 3) :
    projectedPieceTiles n a b (thirdPieceOf (physicalInterfaceCubeTranslate u φ.1)
      (i.1 + QuotientAddGroup.mk (axisPlanePoint 2 u), i.2)) =
      (projectedPieceTiles n a b (thirdPieceOf φ.1 i)).image
        (periodicTileShift n a b (diagProj u)) := by
  obtain ⟨γ, hγ, hrep⟩ := interfaceThird_representative_period (axisPlanePoint 2 u) i.1
  have hx : slotRep (i.1 + QuotientAddGroup.mk (axisPlanePoint 2 u)) =
      slotRep i.1 + axisPlanePoint 2 u + axisPlanePoint 2 γ := by
    rw [hrep]
    abel
  by_cases hk : i.2 = 0
  · simpa [thirdPieceOf, hk, hx] using
      interfaceThird_dot_projected_add_period φ hm he u γ hγ (slotRep i.1)
  · simpa [thirdPieceOf, hk, hx] using
      interfaceThird_wall_projected_add_period φ hm he u γ hγ (slotRep i.1) (kindWall i.2)

/-- Every third-stage piece has a translated projected counterpart. -/
theorem interfaceThird_pieces_forward
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u : Cube) (S : Finset (VSlot n a b)) {p : StackCoverPiece}
    (hp : p ∈ thirdStagePieces φ.1 S) :
    ∃ q ∈ thirdStagePieces (physicalInterfaceCubeTranslate u φ.1)
      (S.image (fun s => s + QuotientAddGroup.mk (axisPlanePoint 2 u))),
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  obtain ⟨i, hi, rfl⟩ := (mem_thirdStagePieces_iff _ _ _).mp hp
  refine ⟨thirdPieceOf (physicalInterfaceCubeTranslate u φ.1)
      (i.1 + QuotientAddGroup.mk (axisPlanePoint 2 u), i.2),
    (mem_thirdStagePieces_iff _ _ _).mpr
      ⟨(i.1 + QuotientAddGroup.mk (axisPlanePoint 2 u), i.2), ?_, rfl⟩, ?_⟩
  · exact (interfaceThirdValid_translate S (axisPlanePoint 2 u) i).mpr hi
  · exact interfaceThird_piece_projected_translate φ hm he u i

/-- Every translated third-stage piece has an original projected counterpart. -/
theorem interfaceThird_pieces_backward
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u : Cube) (S : Finset (VSlot n a b)) {q : StackCoverPiece}
    (hq : q ∈ thirdStagePieces (physicalInterfaceCubeTranslate u φ.1)
      (S.image (fun s => s + QuotientAddGroup.mk (axisPlanePoint 2 u)))) :
    ∃ p ∈ thirdStagePieces φ.1 S,
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  obtain ⟨⟨s, k⟩, hi, rfl⟩ := (mem_thirdStagePieces_iff _ _ _).mp hq
  let i : VSlot n a b × Fin 3 := (s - QuotientAddGroup.mk (axisPlanePoint 2 u), k)
  have his : i.1 + QuotientAddGroup.mk (axisPlanePoint 2 u) = s := sub_add_cancel _ _
  have hi' : ThirdValid S i := by
    apply (interfaceThirdValid_translate S (axisPlanePoint 2 u) i).mp
    simpa [his, i] using hi
  refine ⟨thirdPieceOf φ.1 i, (mem_thirdStagePieces_iff _ _ _).mpr ⟨i, hi', rfl⟩, ?_⟩
  simpa [his, i] using interfaceThird_piece_projected_translate φ hm he u i

/-- The slot set of a translated nonempty vertical defect is the translated slot set. -/
theorem interfaceThirdDefect_slots_translate
    {n a b : ℕ+} {σ σ' : Cube → Bool} (u : Cube)
    (h : σ' = physicalInterfaceCubeTranslate u σ)
    (d : AxisTorusDefect n a b 2 σ) (hne : d.support.Nonempty) :
    axisDefectStackCoverSlots (interfaceTranslateAxisDefect u h d) =
      (axisDefectStackCoverSlots d).image
        (fun q => q + QuotientAddGroup.mk (axisPlanePoint 2 u)) := by
  ext s
  obtain ⟨x, rfl⟩ := Quotient.exists_rep s
  change x ∈ thirdSlotRegion (axisDefectStackCoverSlots (interfaceTranslateAxisDefect u h d)) ↔
    x ∈ thirdSlotRegion ((axisDefectStackCoverSlots d).image
      (fun q => q + QuotientAddGroup.mk (axisPlanePoint 2 u)))
  rw [interfaceThirdDefect_slotRegion_translate u h d hne,
    interfaceThirdSlotRegion_translate]

/-- The cover of a nonempty translated vertical defect matches piece by piece. -/
theorem interfaceThirdDefect_pieces_forward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    {σ σ' : Cube → Bool} (hσ : σ' = physicalInterfaceCubeTranslate u σ)
    (d : AxisTorusDefect n a b 2 σ) (hne : d.support.Nonempty)
    {p : StackCoverPiece} (hp : p ∈ thirdStagePieces φ.1 (axisDefectStackCoverSlots d)) :
    ∃ q ∈ thirdStagePieces φ'.1 (axisDefectStackCoverSlots (interfaceTranslateAxisDefect u hσ d)),
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  rw [interfaceThirdDefect_slots_translate u hσ d hne, h]
  exact interfaceThird_pieces_forward φ hm he u _ hp

/-- The reverse piece correspondence for a translated vertical defect. -/
theorem interfaceThirdDefect_pieces_backward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    (hm : IsMonotoneSurface φ.1) (he : HasFiberEnds 2 φ.1)
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    {σ σ' : Cube → Bool} (hσ : σ' = physicalInterfaceCubeTranslate u σ)
    (d : AxisTorusDefect n a b 2 σ) (hne : d.support.Nonempty)
    {q : StackCoverPiece}
    (hq : q ∈ thirdStagePieces φ'.1 (axisDefectStackCoverSlots (interfaceTranslateAxisDefect u hσ d))) :
    ∃ p ∈ thirdStagePieces φ.1 (axisDefectStackCoverSlots d),
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  apply interfaceThird_pieces_backward φ hm he u (axisDefectStackCoverSlots d)
  simpa only [interfaceThirdDefect_slots_translate u hσ d hne, h] using hq

end
end TiltedIsing.Impl.Transfer
