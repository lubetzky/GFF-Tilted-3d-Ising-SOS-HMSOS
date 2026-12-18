-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryLatticeFootprintPattern
public import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes

/-!
# The complete-wall presentation under a common lift shift

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: the complete wall rows, and hence their retained
long-row tubes, are fixed by the recovered footprint columns.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Correspondence of D‡ columns under the lift ambiguity. -/
def footprintNeighborhoodLatticeEquiv (v : Cube) (D : Finset Square) :
    ↥(footprintStackNeighborhood (latticeShiftSupport v D)) ≃ ↥(footprintStackNeighborhood D) where
  toFun x := ⟨x.val + (v.1, v.2.1), (mem_footprintStackNeighborhood_latticeShift v D x).mp x.property⟩
  invFun x := ⟨x.val - (v.1, v.2.1), (mem_footprintStackNeighborhood_latticeShift v D _).mpr
    (by simpa only [sub_add_cancel] using x.property)⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

/-- Correspondence of the edges whose endpoints both lie in D‡. -/
def footprintEdgesLatticeEquiv (v : Cube) (D : Finset Square) :
    ↥(footprintStackEdges (latticeShiftSupport v D)) ≃ ↥(footprintStackEdges D) where
  toFun e := ⟨(e.val.1 + (v.1, v.2.1), e.val.2), (mem_footprintStackEdges_latticeShift v D e).mp e.property⟩
  invFun e := ⟨(e.val.1 - (v.1, v.2.1), e.val.2), (mem_footprintStackEdges_latticeShift v D _).mpr
    (by simpa only [sub_add_cancel] using e.property)⟩
  left_inv e := Subtype.ext (by simp)
  right_inv e := Subtype.ext (by simp)

/-- Reindex the existing dot-and-complete-wall cover; no new cover
pieces or tiling choices are introduced (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
def footprintPiecesLatticeEquiv (v : Cube) (D : Finset Square) :
    (↥(footprintStackNeighborhood (latticeShiftSupport v D)) ⊕
      ↥(footprintStackEdges (latticeShiftSupport v D))) ≃
      (↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D)) :=
  Equiv.sumCongr (footprintNeighborhoodLatticeEquiv v D) (footprintEdgesLatticeEquiv v D)

/-- Translate a dot or a complete straight wall row, Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]. -/
def translatedPiece (t : HexCoord) : StackCoverPiece → StackCoverPiece :=
  Sum.map (translatedEdge t) (translatedRow t)

/-- Complete wall rows, dots, and their indexing commute with physical
translation (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem footprintStackPieces_latticeShift (v : Cube) (φ : PlanarFootprintReference)
    (D : Finset Square)
    (i : ↥(footprintStackNeighborhood (latticeShiftSupport v D)) ⊕
      ↥(footprintStackEdges (latticeShiftSupport v D))) :
    footprintStackPieces (latticeShiftReference v φ).spin (latticeShiftSupport v D) i =
      translatedPiece (-diagProj v) (footprintStackPieces φ.spin D
        (footprintPiecesLatticeEquiv v D i)) := by
  cases i with
  | inl x =>
    change Sum.inl (plaquetteEdge (footprintStackDot (latticeShiftReference v φ).spin x.val).1 2) =
      Sum.inl (translatedEdge (-diagProj v)
        (plaquetteEdge (footprintStackDot φ.spin (x.val + (v.1,v.2.1))).1 2))
    congr 1
    rw [← translatedEdge_plaquette]
    congr 1
    ext <;> simp [footprintStackDot, latticeShiftReference_column, Prod.add_def,
      Prod.sub_def] <;> ring
  | inr e =>
    change Sum.inr (footprintStackRow (latticeShiftReference v φ).spin e.val) =
      Sum.inr (translatedRow (-diagProj v) (footprintStackRow φ.spin
        (e.val.1 + (v.1,v.2.1), e.val.2)))
    congr 1
    have hn : footprintStackNeighbor e.val.1 e.val.2 + (v.1,v.2.1) =
        footprintStackNeighbor (e.val.1 + (v.1,v.2.1)) e.val.2 := by
      unfold footprintStackNeighbor
      abel
    simp only [footprintStackRow, latticeShiftReference_column]
    rw [hn]
    by_cases hd : e.val.2 = 0
    all_goals
      simp [footprintStackRow, translatedRow, latticeShiftReference_column, hn,
        hd, Prod.add_def, diagProj, StraightRow.mk.injEq, Prod.ext_iff]
      <;> omega

end
end TiltedIsing.Impl.Lozenge
