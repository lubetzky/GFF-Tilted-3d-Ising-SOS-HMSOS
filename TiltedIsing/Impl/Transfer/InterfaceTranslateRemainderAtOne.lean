-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessAtOne
public import TiltedIsing.Impl.Transfer.InterfaceTranslateFamilyRemainder

/-! # Remainder translation at cutoff one -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance remainderAtOneTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- The family row remainder commutes with translation at every cutoff at least one. -/
theorem interfaceFamilyRowRemainder_translate_of_one_le
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (L : ℝ) (hL : 1 ≤ L) :
    periodicRowRemainder n a b
      (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
      (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
        interfaceAtomTr_injective u h⟩)) => i.1) L =
    (periodicRowRemainder n a b (familyTiles B)
      (fun i : ↥(familyPieces B) => i.1) L).image (periodicTileShift n a b (diagProj u)) := by
  let B' := B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩
  let p := fun i : ↥(familyPieces B) => i.1
  let q := fun i : ↥(familyPieces B') => i.1
  let t := periodicTileShift n a b (diagProj u)
  obtain ⟨hf, hg⟩ := interfaceFamilyRetained_class_translate_of_one_le u h B L hL
  have hremoved (x : PeriodicTile n a b) :
      t x ∈ (retainedRows q L).biUnion (fun j => projectedPieceTiles n a b (q j)) ↔
        x ∈ (retainedRows p L).biUnion (fun i => projectedPieceTiles n a b (p i)) := by
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, hx⟩
      obtain ⟨i, he, _⟩ := hg ⟨j, hj⟩
      change projectedPieceTiles n a b (q j) = (projectedPieceTiles n a b (p i.1)).image t at he
      rw [he] at hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      exact ⟨i.1, i.2, (t.injective hyx) ▸ hy⟩
    · rintro ⟨i, hi, hx⟩
      obtain ⟨j, he, _⟩ := hf ⟨i, hi⟩
      change projectedPieceTiles n a b (q j.1) = (projectedPieceTiles n a b (p i)).image t at he
      exact ⟨j.1, j.2, he.symm ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hP : familyTiles B' = (familyTiles B).image t := by
    simpa [B', t, Finset.map_eq_image] using interfaceFamilyTiles_translate u h B
  have hmem (S : Finset (PeriodicTile n a b)) (x : PeriodicTile n a b) :
      t x ∈ S.image t ↔ x ∈ S := by
    constructor
    · intro hs
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hs
      exact (t.injective he) ▸ hy
    · intro hs
      exact Finset.mem_image.mpr ⟨x, hs, rfl⟩
  change periodicRowRemainder n a b (familyTiles B') q L =
    (periodicRowRemainder n a b (familyTiles B) p L).image t
  ext z
  obtain ⟨x, rfl⟩ := t.surjective z
  rw [hmem]
  simp only [periodicRowRemainder, Finset.mem_sdiff, hP, hmem]
  exact and_congr_right (fun _ => not_congr (hremoved x))

end
end TiltedIsing.Impl.Transfer
