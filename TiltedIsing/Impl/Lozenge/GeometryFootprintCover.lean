-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFootprintStacks
public import TiltedIsing.Impl.Lozenge.GeometryProposition

/-!
# Projecting complete footprint stacks to straight lozenge rows

This is the cover used in §3.1.2 [`sec:fattening`]. All
tiles are the `plaquetteEdge` of the relabeled reference faces.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

noncomputable section

/-- The straight row of a complete wall stack, §3.1.2 [`sec:fattening`].
Read its levels from top to bottom so that the row step is positive. -/
def footprintStackRow (φ : Cube → Bool) (e : Square × Fin 2) : StraightRow where
  start := if e.2 = 0 then
    (e.1.1 - (TiltedIsing.columnHeight φ e.1 - 1),
      e.1.2 - (TiltedIsing.columnHeight φ e.1 - 1))
    else (e.1.1 - (TiltedIsing.columnHeight φ e.1 - 1) - 1,
      e.1.2 - (TiltedIsing.columnHeight φ e.1 - 1))
  orientation := if e.2 = 0 then 0 else 1
  direction := 1
  length := (TiltedIsing.columnHeight φ e.1 -
    TiltedIsing.columnHeight φ (footprintStackNeighbor e.1 e.2)).toNat

/-- Projection of every consecutive wall level gives the corresponding row tile. -/
theorem footprintStackRow_tile (φ : Cube → Bool) (e : Square × Fin 2) (k : ℕ) :
    (footprintStackRow φ e).tile k =
      plaquetteEdge (e.1.1, e.1.2, TiltedIsing.columnHeight φ e.1 - 1 - k)
        (if e.2 = 0 then 0 else 1) := by
  rcases e with ⟨⟨x, y⟩, d⟩
  fin_cases d <;>
    ext <;> simp [footprintStackRow, StraightRow.tile, rowStep, plaquetteEdge,
      blackVertex, whiteVertex, honeycombNeighborCoord, diagProj] <;> ring

/-- The row consists of exactly the projected levels of the complete wall;
there is no truncation of a stack (§3.1.2 [`sec:fattening`]). -/
theorem footprintStackRow_tiles (φ : Cube → Bool) (e : Square × Fin 2) :
    (footprintStackRow φ e).tiles =
      (footprintStackLevels φ e).image
        (fun z => plaquetteEdge (footprintStackBond e z).1 (footprintStackBond e z).2) := by
  ext a
  simp only [StraightRow.tiles, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨TiltedIsing.columnHeight φ e.1 - 1 - k, ?_, ?_⟩
    · simp only [footprintStackLevels, Finset.mem_Ico]
      simp only [footprintStackRow] at hk
      omega
    · exact (footprintStackRow_tile φ e k).symm
  · rintro ⟨z, hz, rfl⟩
    simp only [footprintStackLevels, Finset.mem_Ico] at hz
    let k := (TiltedIsing.columnHeight φ e.1 - 1 - z).toNat
    have hkz : TiltedIsing.columnHeight φ e.1 - 1 - k = z := by dsimp [k]; omega
    refine ⟨k, ?_, ?_⟩
    · simp only [footprintStackRow]
      dsimp [k]
      omega
    · rw [footprintStackRow_tile, hkz]
      rfl

/-- The finite pattern of the reference footprint, §3.1.2 [`sec:fattening`]. -/
def footprintStackPattern (φ : Cube → Bool) (D : Finset Square) :
    Finset (HexVertex × HexVertex) :=
  (footprintStackBonds φ D).image fun b => plaquetteEdge b.1 b.2

theorem footprintStackPattern_coe (φ : Cube → Bool) (hgraph : IsGraphConfiguration φ)
    (D : Finset Square) :
    (footprintStackPattern φ D : Set _) = footprintTileSet φ (nbhd2 (D : Set Square)) := by
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hb' : b ∈ Subtype.val '' footprintPlaquettes φ (nbhd2 (D : Set Square)) := by
      rw [← footprintStackBonds_eq φ hgraph D]
      exact hb
    obtain ⟨q, hq, rfl⟩ := hb'
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨q.val, ?_, rfl⟩
    rw [← Finset.mem_coe, footprintStackBonds_eq φ hgraph D]
    exact ⟨q, hq, rfl⟩

/-- The cover has one singleton per dot and one row per complete wall,
§3.1.2 [`sec:fattening`]. Its index type omits edges outside `D‡`. -/
def footprintStackPieces (φ : Cube → Bool) (D : Finset Square) :
    (↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D)) → StackCoverPiece
  | .inl x => .inl (plaquetteEdge (footprintStackDot φ x.val).1 (footprintStackDot φ x.val).2)
  | .inr e => .inr (footprintStackRow φ e.val)

theorem footprintStackPieces_count (D : Finset Square) :
    Fintype.card (↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D)) ≤
      75 * D.card := by
  simp only [Fintype.card_sum, Fintype.card_coe]
  have h₁ := footprintStackNeighborhood_card_le D
  have h₂ := footprintStackEdges_card_le D
  omega

/-- The singleton/row cover is the entire reference footprint, §3.1.2 [`sec:fattening`]. -/
theorem footprintStackPieces_cover (φ : Cube → Bool) (D : Finset Square) :
    footprintStackPattern φ D = Finset.univ.biUnion
      (fun i => pieceTiles (footprintStackPieces φ D i)) := by
  classical
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨.inl ⟨x, hx⟩, Finset.mem_singleton_self _⟩
    · obtain ⟨e, he, hb⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨.inr ⟨e, he⟩, ?_⟩
      change _ ∈ (footprintStackRow φ e).tiles
      rw [footprintStackRow_tiles]
      exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  · rintro ⟨i, hi⟩
    rcases i with x | e
    · have heq := Finset.mem_singleton.mp hi
      rw [heq]
      apply Finset.mem_image.mpr
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩), rfl⟩
    · change a ∈ (footprintStackRow φ e.val).tiles at hi
      rw [footprintStackRow_tiles] at hi
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
      apply Finset.mem_image.mpr
      refine ⟨_, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e.val, e.property, ?_⟩), rfl⟩
      exact Finset.mem_image.mpr ⟨z, hz, rfl⟩

end

end TiltedIsing.Impl.Lozenge
