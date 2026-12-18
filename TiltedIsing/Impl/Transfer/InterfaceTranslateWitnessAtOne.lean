-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateRetainedAtOne
public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessClassExistence

/-! # Translation of the six retained-row classes -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance witnessAtOneTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Each projected tube class of a family cover commutes with physical translation. -/
theorem interfaceFamilyWitnessClass_translate_of_one_le
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (L R : ℝ) (hL : 1 ≤ L)
    (r : Fin 3 × Fin 3) :
    let B' := B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩
    let p := fun i : ↥(familyPieces B) => i.1
    let q := fun i : ↥(familyPieces B') => i.1
    projectedTubeClassTiles n a b (surfacePlaquetteImage φ'.1) (retainedRow q L) r R =
      (projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1) (retainedRow p L) r R).map
        (periodicTileShift n a b (diagProj u)).toEmbedding := by
  dsimp only
  let B' := B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩
  let p := fun i : ↥(familyPieces B) => i.1
  let q := fun i : ↥(familyPieces B') => i.1
  have hs : φ' = sosLocalitySurfaceShift (-u) φ := by
    apply Subtype.ext
    rw [h]
    funext c
    simp [physicalInterfaceCubeTranslate, sosLocalitySurfaceShift, sosLocalitySpinShift, sub_eq_add_neg]
  obtain ⟨hf, hg⟩ := interfaceFamilyRetained_class_translate_of_one_le u h B L hL
  have ht := interfaceWitness_class_shift_of_rowExistence hφ (-u)
    (retainedRow p L) (retainedRow q L) r R
    (by intro i; exact (familyPieces_rows B i.1.2 (retainedRow_piece p L i)).1)
    (by intro j; rw [← hs]; exact (familyPieces_rows B' j.1.2 (retainedRow_piece q L j)).1)
    (by
      intro i
      obtain ⟨j, he, hc⟩ := hf i
      refine ⟨j, hc, ?_⟩
      change projectedPieceTiles n a b (q j.1) = (projectedPieceTiles n a b (p i.1)).image
        (periodicTileShift n a b (diagProj u)) at he
      rw [retainedRow_piece p L i, retainedRow_piece q L j] at he
      rw [← interfacePeriodicTileShift_eq_sos]
      ext x
      simpa only [projectedPieceTiles, Finset.mem_image] using
        Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => x ∈ F) he))
    (by
      intro j
      obtain ⟨i, he, hc⟩ := hg j
      refine ⟨i, hc, ?_⟩
      change projectedPieceTiles n a b (q j.1) = (projectedPieceTiles n a b (p i.1)).image
        (periodicTileShift n a b (diagProj u)) at he
      rw [retainedRow_piece p L i, retainedRow_piece q L j] at he
      rw [← interfacePeriodicTileShift_eq_sos]
      ext x
      simpa only [projectedPieceTiles, Finset.mem_image] using
        Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => x ∈ F) he))
  simpa only [← hs, ← interfacePeriodicTileShift_eq_sos] using ht

/-- The exceptional-orientation count in the family witness is translation invariant. -/
theorem interfaceFamilyWitnessExceptionalCounts_translate_of_one_le
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (L R : ℝ) (hL : 1 ≤ L) :
    let B' := B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩
    let p := fun i : ↥(familyPieces B) => i.1
    let q := fun i : ↥(familyPieces B') => i.1
    (∑ r : Fin 3 × Fin 3,
      ({x ∈ (projectedTubeClassTiles n a b (surfacePlaquetteImage φ'.1)
        (retainedRow q L) r R : Set (PeriodicTile n a b)) | x.2 = r.2}.encard : ENNReal)) =
    ∑ r : Fin 3 × Fin 3,
      ({x ∈ (projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1)
        (retainedRow p L) r R : Set (PeriodicTile n a b)) | x.2 = r.2}.encard : ENNReal) := by
  dsimp only
  apply interfaceWitness_exceptionalCounts_shift (diagProj u)
  intro r
  exact interfaceFamilyWitnessClass_translate_of_one_le u h B L R hL r

end
end TiltedIsing.Impl.Transfer
