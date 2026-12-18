-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceChartCanonicalRows

/-! # Intrinsic direction of a nonsingleton planar row -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

/-- Two planar presentations of the same row of at least two tiles have the
same direction. The two distinct row steps are linearly independent. -/
theorem planarRow_direction_eq_of_tiles_eq (J K : StraightRow)
    (hcard : 2 ≤ J.length) (h : J.tiles = K.tiles) : J.direction = K.direction := by
  have h0 : J.tile 0 ∈ K.tiles := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have h1 : J.tile 1 ∈ K.tiles := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
  have ho : J.orientation = K.orientation := by
    have e := congrArg (fun t : _ × _ => edgeOrientation t.1 t.2) hi
    simpa only [(J.tile_adj 0).2, (K.tile_adj i).2] using e.symm
  have hx0 := congrArg (fun t : HexVertex × HexVertex => t.1.1.1) hi
  have hy0 := congrArg (fun t : HexVertex × HexVertex => t.1.1.2) hi
  have hx1 := congrArg (fun t : HexVertex × HexVertex => t.1.1.1) hj
  have hy1 := congrArg (fun t : HexVertex × HexVertex => t.1.1.2) hj
  change (K.start + i • rowStep K.orientation K.direction).1 =
    (J.start + 0 • rowStep J.orientation J.direction).1 at hx0
  change (K.start + i • rowStep K.orientation K.direction).2 =
    (J.start + 0 • rowStep J.orientation J.direction).2 at hy0
  change (K.start + j • rowStep K.orientation K.direction).1 =
    (J.start + 1 • rowStep J.orientation J.direction).1 at hx1
  change (K.start + j • rowStep K.orientation K.direction).2 =
    (J.start + 1 • rowStep J.orientation J.direction).2 at hy1
  rcases J with ⟨p, a, d, l⟩
  rcases K with ⟨q, b, e, m⟩
  dsimp at ho
  subst b
  fin_cases a <;> fin_cases d <;> fin_cases e <;>
    simp_all [rowStep, Prod.fst_add, Prod.snd_add] <;> omega

/-- A nonsingleton incidence has an intrinsic planar row direction. -/
theorem planarHistory_componentSlice_row_direction_unique
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}
    (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    {C : h.overlapGraph.ConnectedComponent} (p : SosPlanarComponentSlice h C)
    (J K : StraightRow) (hJ : J.tiles = planarHistory_componentSliceTiles h hS p)
    (hK : K.tiles = planarHistory_componentSliceTiles h hS p)
    (hc : 2 ≤ (planarHistory_componentSliceTiles h hS p).card) :
    J.direction = K.direction := by
  apply planarRow_direction_eq_of_tiles_eq J K
  · simpa [← J.card_tiles, hJ] using hc
  · exact hJ.trans hK.symm

end TiltedIsing.Impl.Transfer
