-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceThirdStageCover
public import TiltedIsing.Impl.Interface.InterfaceWitnessRowIndependence

/-! # Locality of third-stage reference walls

The complete vertical wall and its tube in the stack cover depend on the two
endpoint column heights (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]; §4 [`sec:model-grassmann`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge

/-- Equal endpoint heights give the same complete third-stage wall. -/
theorem verticalWallRow_eq_of_columnHeights_eq
    (σ τ : Cube → Bool) (x : Square) (j : Fin 2)
    (hx : TiltedIsing.columnHeight σ x = TiltedIsing.columnHeight τ x)
    (hy : TiltedIsing.columnHeight σ (verticalNeighbor x j) =
      TiltedIsing.columnHeight τ (verticalNeighbor x j)) :
    verticalWallRow σ x j = verticalWallRow τ x j := by
  simp [verticalWallRow, hx, hy]

/-- Under equal endpoint heights and a common planar tiling, the wall tubes
used by the witness construction coincide. -/
theorem verticalWallTube_eq_of_columnHeights_eq
    (σ τ : Cube → Bool) (x : Square) (j : Fin 2)
    (hx : TiltedIsing.columnHeight σ x = TiltedIsing.columnHeight τ x)
    (hy : TiltedIsing.columnHeight σ (verticalNeighbor x j) =
      TiltedIsing.columnHeight τ (verticalNeighbor x j))
    (T : Set (HexVertex × HexVertex)) (R : ℝ) :
    straightTube T (verticalWallRow σ x j) R =
      straightTube T (verticalWallRow τ x j) R := by
  rw [verticalWallRow_eq_of_columnHeights_eq σ τ x j hx hy]

/-- Agreement of the reference heights at every valid slot and wall endpoint
preserves the actual third-stage row-and-dot cover. -/
theorem thirdStagePieces_eq_of_columnHeights_eq
    {n Θ₁ Θ₂ : ℕ+} (σ τ : Cube → Bool) (Sl : Finset (VSlot n Θ₁ Θ₂))
    (h : ∀ i, ThirdValid Sl i →
      TiltedIsing.columnHeight σ (slotRep i.1) = TiltedIsing.columnHeight τ (slotRep i.1) ∧
      TiltedIsing.columnHeight σ (verticalNeighbor (slotRep i.1) (kindWall i.2)) =
        TiltedIsing.columnHeight τ (verticalNeighbor (slotRep i.1) (kindWall i.2))) :
    thirdStagePieces σ Sl = thirdStagePieces τ Sl := by
  ext p
  rw [mem_thirdStagePieces_iff, mem_thirdStagePieces_iff]
  have heq : ∀ i, ThirdValid Sl i → thirdPieceOf σ i = thirdPieceOf τ i := by
    intro i hi
    obtain ⟨hx, hy⟩ := h i hi
    unfold thirdPieceOf
    split
    · simp [verticalDotEdge, hx]
    · rw [verticalWallRow_eq_of_columnHeights_eq σ τ _ _ hx hy]
  constructor <;> rintro ⟨i, hi, hp⟩
  · exact ⟨i, hi, (heq i hi).symm.trans hp⟩
  · exact ⟨i, hi, (heq i hi).trans hp⟩

end TiltedIsing.Impl.Interface
