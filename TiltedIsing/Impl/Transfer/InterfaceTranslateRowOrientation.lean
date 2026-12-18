-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessClasses

/-! # Orientation of projected rows -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Projecting a tile of a straight row retains its orientation. -/
theorem interfaceProjectedRowTile_orientation (n a b : ℕ+) (J : StraightRow) (k : ℕ) :
    (projectPeriodicTile n a b (J.tile k)).2 = J.orientation := by
  exact (J.tile_adj k).2

/-- Two rows sharing a projected tile have the same orientation. -/
theorem interfaceProjectedRows_orientation_eq {n a b : ℕ+} (J K : StraightRow)
    (h : ∃ q, q ∈ J.tiles.image (projectPeriodicTile n a b) ∧
      q ∈ K.tiles.image (projectPeriodicTile n a b)) : J.orientation = K.orientation := by
  obtain ⟨q, hJ, hK⟩ := h
  obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hJ
  obtain ⟨y, hy, hyq⟩ := Finset.mem_image.mp hK
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  calc
    J.orientation = (projectPeriodicTile n a b (J.tile i)).2 :=
      (interfaceProjectedRowTile_orientation n a b J i).symm
    _ = (projectPeriodicTile n a b (K.tile j)).2 := congrArg Prod.snd (hxq.trans hyq.symm)
    _ = K.orientation := interfaceProjectedRowTile_orientation n a b K j

/-- Corresponding nonempty projected rows preserve orientation under translation. -/
theorem interfaceTranslatedRows_orientation_eq {n a b : ℕ+} (v : Cube)
    (J K : StraightRow) (hJ : 0 < J.length)
    (hproj : K.tiles.image (projectPeriodicTile n a b) =
      (J.tiles.image (projectPeriodicTile n a b)).image
        (sosPeriodicTileTranslate n a b (-diagProj v))) :
    K.orientation = J.orientation := by
  have heq : K.tiles.image (projectPeriodicTile n a b) =
      (translatedRow (-diagProj v) J).tiles.image (projectPeriodicTile n a b) := by
    rw [interfaceTranslateRow_project]
    exact hproj
  have hne : (K.tiles.image (projectPeriodicTile n a b)).Nonempty := by
    rw [heq, interfaceTranslateRow_project]
    refine ⟨sosPeriodicTileTranslate n a b (-diagProj v)
      (projectPeriodicTile n a b (J.tile 0)), Finset.mem_image.mpr
        ⟨projectPeriodicTile n a b (J.tile 0), ?_, rfl⟩⟩
    exact Finset.mem_image.mpr ⟨J.tile 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hJ, rfl⟩, rfl⟩
  obtain ⟨q, hq⟩ := hne
  have hor := interfaceProjectedRows_orientation_eq K (translatedRow (-diagProj v) J)
    ⟨q, hq, heq ▸ hq⟩
  exact hor

/-- A single tile does not determine the direction, hence not the class, of a row.
This rules out recovering a row class from its projected tile set without a length
or further geometric hypothesis. -/
theorem interfaceSingletonRows_class_ambiguous (n a b : ℕ+) :
    ∃ J K : StraightRow,
      J.tiles.image (projectPeriodicTile n a b) =
        K.tiles.image (projectPeriodicTile n a b) ∧ rowClass J ≠ rowClass K := by
  let J : StraightRow := ⟨0, 0, 0, 1⟩
  let K : StraightRow := ⟨0, 0, 1, 1⟩
  refine ⟨J, K, ?_, ?_⟩
  · simp [J, K, StraightRow.tiles, StraightRow.tile]
  · simp [J, K, rowClass, rowExceptionalOrientation]

end
end TiltedIsing.Impl.Transfer
