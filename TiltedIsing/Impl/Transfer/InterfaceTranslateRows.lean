-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateStack

/-! # Translation of projected rows and tubes -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
variable {n a b : ℕ+} {φ : PeriodicTorusSurface n a b}

/-- A translated row projects to the translation of its projected tiles. -/
theorem interfaceTranslateRow_project (v : Cube) (J : StraightRow) :
    (translatedRow (-diagProj v) J).tiles.image (projectPeriodicTile n a b) =
      (J.tiles.image (projectPeriodicTile n a b)).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) := by
  rw [translatedRow_tiles]
  simp only [translatedPattern, Equiv.finsetCongr_apply, Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro e _
  exact (sosPeriodicTileTranslate_project n a b (-diagProj v) e).symm

/-- Translation carries a row lying in the reference into the translated reference. -/
theorem interfaceTranslateRow_subset (hφ : IsMonotoneSurface φ.1) (v : Cube) (J : StraightRow)
    (hJ : (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1) :
    ((translatedRow (-diagProj v) J).tiles : Set _) ⊆
      surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 := by
  intro e he
  rw [translatedRow_tiles, translatedPattern, Equiv.finsetCongr_apply,
    Finset.map_eq_image, Finset.coe_image] at he
  obtain ⟨p, hp, rfl⟩ := he
  exact (latticeShiftReference_tiling v (planarHistory_reference φ hφ) p).mpr (hJ hp)

/-- Projected tube membership is invariant under simultaneous translation of the row and reference. -/
theorem interfaceTranslateTube_mem (hφ : IsMonotoneSurface φ.1) (v : Cube) (J : StraightRow)
    (R : ℝ) (t : PeriodicTile n a b) :
    sosPeriodicTileTranslate n a b (-diagProj v) t ∈
      projectedTube n a b (surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
        (translatedRow (-diagProj v) J) R ↔
      t ∈ projectedTube n a b (surfacePlaquetteImage φ.1) J R := by
  let u := -diagProj v
  let e := sosPeriodicTileTranslate n a b u
  have hm (q : HexVertex × HexVertex) :
      translatedEdge u q ∈ straightTube (surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
        (translatedRow u J) R ↔ q ∈ straightTube (surfacePlaquetteImage φ.1) J R :=
    straightTube_latticeShift_mem v (planarHistory_reference φ hφ) J R q
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨p, rfl⟩ := (edgeTranslationEquiv u).surjective q
    change projectPeriodicTile n a b (translatedEdge u p) = e t at he
    rw [← sosPeriodicTileTranslate_project] at he
    exact ⟨p, (hm p).mp hq, e.injective he⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨translatedEdge u q, (hm q).mpr hq, (sosPeriodicTileTranslate_project n a b u q).symm⟩

/-- Rows with the same translated projected tiles have corresponding projected tubes.
This allows independently chosen planar representatives of a periodic row. -/
theorem interfaceTranslateTube_of_projectedTiles
    (hφ : IsMonotoneSurface φ.1) (v : Cube) (J K : StraightRow) (R : ℝ)
    (hJ : (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hK : (K.tiles : Set _) ⊆ surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
    (hproj : K.tiles.image (projectPeriodicTile n a b) =
      (J.tiles.image (projectPeriodicTile n a b)).image
        (sosPeriodicTileTranslate n a b (-diagProj v)))
    (t : PeriodicTile n a b) :
    sosPeriodicTileTranslate n a b (-diagProj v) t ∈
      projectedTube n a b (surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1) K R ↔
      t ∈ projectedTube n a b (surfacePlaquetteImage φ.1) J R := by
  have ht : K.tiles.image (projectPeriodicTile n a b) =
      (translatedRow (-diagProj v) J).tiles.image (projectPeriodicTile n a b) := by
    rw [interfaceTranslateRow_project]
    exact hproj
  have htube := sosSmallLocality_projectedTube_eq_of_tileImage_eq
    (physicalFootprintReference (sosLocalitySurfaceShift v φ)
      (sosLocalitySurfaceShift_monotone v φ hφ)) K (translatedRow (-diagProj v) J) R
    hK (interfaceTranslateRow_subset hφ v J hJ) (by
      ext x
      simpa only [Finset.mem_image] using
        Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => x ∈ F) ht))
  change projectedTube n a b (surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1) K R =
    projectedTube n a b (surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
      (translatedRow (-diagProj v) J) R at htube
  rw [htube]
  exact interfaceTranslateTube_mem hφ v J R t

/-- Corresponding projected pieces transport the stack enlargement, including when their
planar row representatives were chosen independently. -/
theorem interfaceTranslateStack_of_projectedPieces
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hφ : IsMonotoneSurface φ.1) (v : Cube)
    (P P' : Finset (PeriodicTile n a b)) (p : ι → StackCoverPiece)
    (q : κ → StackCoverPiece) (e : ι ≃ κ) (L R : ℝ) (hL : 1 < L)
    (hP : P' = P.image (sosPeriodicTileTranslate n a b (-diagProj v)))
    (hp : ∀ i J, p i = .inr J → (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
      Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _))
    (hq : ∀ j K, q j = .inr K →
      (K.tiles : Set _) ⊆ surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ∧
      Set.InjOn (projectPeriodicTile n a b) (K.tiles : Set _))
    (he : ∀ i, projectedPieceTiles n a b (q (e i)) =
      (projectedPieceTiles n a b (p i)).image
        (sosPeriodicTileTranslate n a b (-diagProj v))) :
    periodicStackEnlargement n a b (surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
        P' q L R =
      (sosPeriodicTileTranslate n a b (-diagProj v)) ''
        periodicStackEnlargement n a b (surfacePlaquetteImage φ.1) P p L R := by
  let t := sosPeriodicTileTranslate n a b (-diagProj v)
  apply interfaceTranslateStackEnlargement_of_pieceCorrespondence t _ _ P P' p q e L R hP he
  · intro i
    rw [sosSmallLocality_retained_iff_projectedCard p L hL (fun i J h => (hp i J h).2),
      sosSmallLocality_retained_iff_projectedCard q L hL (fun i J h => (hq i J h).2),
      he, Finset.card_image_of_injective _ t.injective]
  · intro i J K hi hk s
    apply interfaceTranslateTube_of_projectedTiles hφ v J K R (hp i J hi).1 (hq (e i) K hk).1
    have h := he i
    rw [hi, hk] at h
    ext x
    have hx := congrArg (fun F : Finset (PeriodicTile n a b) => x ∈ F) h
    simpa only [projectedPieceTiles, Finset.mem_image] using Iff.of_eq hx

end
end TiltedIsing.Impl.Transfer
