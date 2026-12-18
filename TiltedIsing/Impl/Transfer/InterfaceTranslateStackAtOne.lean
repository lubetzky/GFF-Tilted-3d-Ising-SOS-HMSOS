-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateRemainderAtOne

/-! # Stack enlargement translation at cutoff one -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance stackAtOneTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- The deterministic family stack enlargement commutes with translation at every cutoff
at least one. -/
theorem interfaceFamilyStack_translate_of_one_le
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (L R : ℝ) (hL : 1 ≤ L) :
    periodicStackEnlargement n a b (surfacePlaquetteImage φ'.1)
      (familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩))
      (fun i : ↥(familyPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
        interfaceAtomTr_injective u h⟩)) => i.1) L R =
    (periodicTileShift n a b (diagProj u)) ''
      periodicStackEnlargement n a b (surfacePlaquetteImage φ.1) (familyTiles B)
        (fun i : ↥(familyPieces B) => i.1) L R := by
  let B' := B.map ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩
  let p := fun i : ↥(familyPieces B) => i.1
  let q := fun i : ↥(familyPieces B') => i.1
  let t := periodicTileShift n a b (diagProj u)
  have hs : φ' = sosLocalitySurfaceShift (-u) φ := by
    apply Subtype.ext
    rw [h]
    funext c
    simp [physicalInterfaceCubeTranslate, sosLocalitySurfaceShift, sosLocalitySpinShift, sub_eq_add_neg]
  obtain ⟨hf, hg⟩ := interfaceFamilyRetained_class_translate_of_one_le u h B L hL
  have htube (i : ↥(retainedRows p L)) (j : ↥(retainedRows q L))
      (he : projectedPieceTiles n a b (q j) = (projectedPieceTiles n a b (p i)).image t)
      (x : PeriodicTile n a b) :
      t x ∈ projectedTube n a b (surfacePlaquetteImage φ'.1) (retainedRow q L j) R ↔
        x ∈ projectedTube n a b (surfacePlaquetteImage φ.1) (retainedRow p L i) R := by
    have hproj : (retainedRow q L j).tiles.image (projectPeriodicTile n a b) =
        ((retainedRow p L i).tiles.image (projectPeriodicTile n a b)).image
          (sosPeriodicTileTranslate n a b (-diagProj (-u))) := by
      change projectedPieceTiles n a b (q j.1) =
        (projectedPieceTiles n a b (p i.1)).image t at he
      rw [retainedRow_piece p L i, retainedRow_piece q L j] at he
      rw [← interfacePeriodicTileShift_eq_sos]
      ext x
      simpa only [projectedPieceTiles, Finset.mem_image, t] using
        Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => x ∈ F) he)
    have ht := interfaceTranslateTube_of_projectedTiles hφ (-u) (retainedRow p L i)
      (retainedRow q L j) R
      (familyPieces_rows B i.1.2 (retainedRow_piece p L i)).1
      (by rw [← hs]; exact (familyPieces_rows B' j.1.2 (retainedRow_piece q L j)).1)
      (by
        ext y
        simpa only [Finset.mem_image] using
          Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => y ∈ F) hproj)) x
    simpa only [← hs, ← interfacePeriodicTileShift_eq_sos, t] using ht
  have hu (x : PeriodicTile n a b) :
      t x ∈ (⋃ j : ↥(retainedRows q L), projectedTube n a b (surfacePlaquetteImage φ'.1)
        (retainedRow q L j) R) ↔
      x ∈ (⋃ i : ↥(retainedRows p L), projectedTube n a b (surfacePlaquetteImage φ.1)
        (retainedRow p L i) R) := by
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, he, _⟩ := hg j
      exact ⟨i, (htube i j he x).mp hj⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, he, _⟩ := hf i
      exact ⟨j, (htube i j he x).mpr hi⟩
  have hr := interfaceFamilyRowRemainder_translate_of_one_le (hφ' := hφ') u h B L hL
  change periodicStackEnlargement n a b (surfacePlaquetteImage φ'.1) (familyTiles B') q L R =
    t '' periodicStackEnlargement n a b (surfacePlaquetteImage φ.1) (familyTiles B) p L R
  ext z
  obtain ⟨x, rfl⟩ := t.surjective z
  rw [t.injective.mem_set_image]
  unfold periodicStackEnlargement
  simp only [Set.mem_union, Finset.mem_coe]
  apply or_congr (hu x)
  change t x ∈ periodicRowRemainder n a b (familyTiles B') q L ↔
    x ∈ periodicRowRemainder n a b (familyTiles B) p L
  change periodicRowRemainder n a b (familyTiles B') q L =
    (periodicRowRemainder n a b (familyTiles B) p L).image t at hr
  rw [hr]
  exact t.injective.mem_finset_image

end
end TiltedIsing.Impl.Transfer
