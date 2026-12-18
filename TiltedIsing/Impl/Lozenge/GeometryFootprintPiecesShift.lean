-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFootprintShiftPattern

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
def footprintNeighborhoodShiftEquiv (k : ℤ) (D : Finset Square) :
    ↥(footprintStackNeighborhood (diagonalShiftSupport k D)) ≃ ↥(footprintStackNeighborhood D) where
  toFun x := ⟨x.val + (k, k), (mem_footprintStackNeighborhood_shift k D x).mp x.property⟩
  invFun x := ⟨x.val - (k, k), (mem_footprintStackNeighborhood_shift k D _).mpr
    (by simpa only [sub_add_cancel] using x.property)⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

/-- Correspondence of the edges whose endpoints both lie in D‡. -/
def footprintEdgesShiftEquiv (k : ℤ) (D : Finset Square) :
    ↥(footprintStackEdges (diagonalShiftSupport k D)) ≃ ↥(footprintStackEdges D) where
  toFun e := ⟨(e.val.1 + (k, k), e.val.2), (mem_footprintStackEdges_shift k D e).mp e.property⟩
  invFun e := ⟨(e.val.1 - (k, k), e.val.2), (mem_footprintStackEdges_shift k D _).mpr
    (by simpa only [sub_add_cancel] using e.property)⟩
  left_inv e := Subtype.ext (by simp)
  right_inv e := Subtype.ext (by simp)

/-- Reindex the existing dot-and-complete-wall cover; no new cover
pieces or tiling choices are introduced (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
def footprintPiecesShiftEquiv (k : ℤ) (D : Finset Square) :
    (↥(footprintStackNeighborhood (diagonalShiftSupport k D)) ⊕
      ↥(footprintStackEdges (diagonalShiftSupport k D))) ≃
      (↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D)) :=
  Equiv.sumCongr (footprintNeighborhoodShiftEquiv k D) (footprintEdgesShiftEquiv k D)

/-- The complete cover presentation agrees, including the start,
direction, and length of every wall row (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem footprintStackPieces_eq_of_shifted_columns (φ ψ : Cube → Bool)
    (k : ℤ) (D : Finset Square)
    (heq : ∀ x ∈ footprintStackNeighborhood (diagonalShiftSupport k D),
      TiltedIsing.columnHeight ψ x = TiltedIsing.columnHeight φ (x + (k, k)) - k)
    (i : ↥(footprintStackNeighborhood (diagonalShiftSupport k D)) ⊕
      ↥(footprintStackEdges (diagonalShiftSupport k D))) :
    footprintStackPieces ψ (diagonalShiftSupport k D) i =
      footprintStackPieces φ D (footprintPiecesShiftEquiv k D i) := by
  cases i with
  | inl x =>
    change Sum.inl (plaquetteEdge (footprintStackDot ψ x.val).1 2) =
      Sum.inl (plaquetteEdge (footprintStackDot φ (x.val + (k, k))).1 2)
    congr 1
    have hb : footprintStackDot ψ x.val = diagonalShiftBond k
        (footprintStackDot φ (x.val + (k, k))) := by
      ext <;> simp [footprintStackDot, diagonalShiftBond, heq x.val x.property,
        Prod.add_def, Prod.sub_def] <;> ring
    rw [hb]
    exact plaquetteEdge_diagonalShiftBond k _
  | inr e =>
    change Sum.inr (footprintStackRow ψ e.val) =
      Sum.inr (footprintStackRow φ (e.val.1 + (k, k), e.val.2))
    congr 1
    have hx := (Finset.mem_product.mp (Finset.mem_filter.mp e.property).1).1
    have hy := (Finset.mem_filter.mp e.property).2
    have hn : footprintStackNeighbor e.val.1 e.val.2 + (k, k) =
        footprintStackNeighbor (e.val.1 + (k, k)) e.val.2 := by
      unfold footprintStackNeighbor
      abel
    simp only [footprintStackRow]
    rw [heq _ hx, heq _ hy, hn]
    by_cases hd : e.val.2 = 0
    all_goals
      simp [hd, Prod.add_def,
        StraightRow.mk.injEq, Prod.ext_iff]
      <;> congr 1 <;> omega

end
end TiltedIsing.Impl.Lozenge
