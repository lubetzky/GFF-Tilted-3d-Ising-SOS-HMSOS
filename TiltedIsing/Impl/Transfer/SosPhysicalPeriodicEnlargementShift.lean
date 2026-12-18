-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicHistorySlices
import TiltedIsing.Impl.Sos.PlanarHistoryCarrierEquiv
import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocality
import TiltedIsing.Impl.Lozenge.GeometryLatticeWitness

/-! # Spatial covariance of the actual periodic SOS enlargement -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}

/-- Tube membership commutes with joint spatial translation of the
physical reference, the row, and the torus tile being tested. -/
private theorem projectedTube_shift_iff (hφ : IsMonotoneSurface φ.1) (v : Cube) (J : StraightRow) (R : ℝ)
    (t : PeriodicTile n a b) :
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

private theorem translatedRow_project (v : Cube) (J : StraightRow) :
    (translatedRow (-diagProj v) J).tiles.image (projectPeriodicTile n a b) =
      (J.tiles.image (projectPeriodicTile n a b)).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) := by
  rw [translatedRow_tiles]
  simp only [translatedPattern, Equiv.finsetCongr_apply, Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro e _
  exact (sosPeriodicTileTranslate_project n a b (-diagProj v) e).symm

private theorem translatedRow_in_reference (hφ : IsMonotoneSurface φ.1) (v : Cube) (J : StraightRow)
    (hJ : (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1) :
    ((translatedRow (-diagProj v) J).tiles : Set _) ⊆
      surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 := by
  intro e he
  rw [translatedRow_tiles, translatedPattern, Equiv.finsetCongr_apply,
    Finset.map_eq_image, Finset.coe_image] at he
  obtain ⟨p, hp, rfl⟩ := he
  exact (latticeShiftReference_tiling v (planarHistory_reference φ hφ) p).mpr (hJ hp)

private theorem stackEnlargement_shift
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : PeriodicTile n a b ≃ PeriodicTile n a b) (χ ψ : Set (HexVertex × HexVertex))
    (P P' : Finset (PeriodicTile n a b)) (p : ι → StackCoverPiece) (q : κ → StackCoverPiece)
    (e : ι ≃ κ) (L R : ℝ) (hP : P' = P.image t)
    (hp : ∀ i, projectedPieceTiles n a b (q (e i)) =
      (projectedPieceTiles n a b (p i)).image t)
    (hret : ∀ i, i ∈ retainedRows p L ↔ e i ∈ retainedRows q L)
    (hrow : ∀ i J K, p i = .inr J → q (e i) = .inr K →
      ∀ s, t s ∈ projectedTube n a b ψ K R ↔ s ∈ projectedTube n a b χ J R) :
    periodicStackEnlargement n a b ψ P' q L R =
      t '' periodicStackEnlargement n a b χ P p L R := by
  have hremoved (s : PeriodicTile n a b) :
      t s ∈ (retainedRows q L).biUnion (fun j => projectedPieceTiles n a b (q j)) ↔
        s ∈ (retainedRows p L).biUnion (fun i => projectedPieceTiles n a b (p i)) := by
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, hs⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [hp] at hs
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hs
      exact ⟨i, (hret i).mpr hj, (t.injective he) ▸ hr⟩
    · rintro ⟨i, hi, hs⟩
      refine ⟨e i, (hret i).mp hi, ?_⟩
      rw [hp]
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
  have hmem (S : Finset (PeriodicTile n a b)) (s : PeriodicTile n a b) :
      t s ∈ S.image t ↔ s ∈ S := by
    constructor
    · intro hs
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hs
      exact (t.injective he) ▸ hr
    · intro hs
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
  ext z
  obtain ⟨s, rfl⟩ := t.surjective z
  have himage (F : Set (PeriodicTile n a b)) : t s ∈ t '' F ↔ s ∈ F :=
    t.injective.mem_set_image
  rw [himage]
  change t s ∈ periodicStackEnlargement n a b (ψ) P' q L R ↔
    s ∈ periodicStackEnlargement n a b (χ) P p L R
  unfold periodicStackEnlargement
  simp only [Set.mem_union, Finset.mem_coe, periodicRowRemainder, Finset.mem_sdiff]
  apply or_congr ?_ ?_
  · rw [mem_periodicRetainedTubeUnion_iff, mem_periodicRetainedTubeUnion_iff]
    constructor
    · rintro ⟨j, K, hk, hK, hs⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      have hqret := (mem_retainedRows_iff_exists q L (e i)).mpr ⟨K, hk, hK⟩
      obtain ⟨J, hi, hJ⟩ := (mem_retainedRows_iff_exists p L i).mp ((hret i).mpr hqret)
      exact ⟨i, J, hi, hJ, (hrow i J K hi hk s).mp hs⟩
    · rintro ⟨i, J, hi, hJ, hs⟩
      have hpret := (mem_retainedRows_iff_exists p L i).mpr ⟨J, hi, hJ⟩
      obtain ⟨K, hk, hK⟩ := (mem_retainedRows_iff_exists q L (e i)).mp ((hret i).mp hpret)
      exact ⟨e i, K, hk, hK, (hrow i J K hi hk s).mpr hs⟩
  · rw [hP, hmem]
    apply and_congr_right
    intro _
    simpa only [Finset.mem_biUnion] using not_congr (hremoved s)

/-- The actual periodic enlargement is spatially covariant even in the
low-excess branch, where chosen row lifts can differ across a seam. -/
theorem sosPeriodicEnlargedPattern_shift {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (v : Cube)
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent) :
    sosEnlargedComponentPattern B (sosLocalityHistoryShift v h)
        ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C) =
      (sosEnlargedComponentPattern B h C).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) := by
  by_cases hh : ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
      sosComponentTotalExcess h C
  · exact sosPeriodicEnlargedPattern_shift_of_highExcess B v h C hh
  let h' := sosLocalityHistoryShift v h
  let C' := (sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C
  let φ' := sosLocalitySurfaceShift v φ
  let hφ' := sosLocalitySurfaceShift_monotone v φ hφ
  let P := sosStackCoverComponentPeriodicTiles h C
  let P' := sosStackCoverComponentPeriodicTiles h' C'
  let p := sosStackCoverComponentPeriodicPieces h C
  let q := sosStackCoverComponentPeriodicPieces h' C'
  let e := sosPeriodicStackCoverSliceShift h C v
  let t := sosPeriodicTileTranslate n a b (-diagProj v)
  let L := historyLength β
  let R := historyRadius β
  have hP : P' = P.image t := sosPeriodicBaseComponentTiles_shift v h C
  have hl' : sosComponentTotalExcess h' C' < (P'.card : ℝ) / Real.sqrt β := by
    rw [hP, Finset.card_image_of_injective _ t.injective, sosPeriodicBaseComponentExcess_shift]
    exact lt_of_not_ge hh
  have hp (i) : projectedPieceTiles n a b (q (e i)) =
      (projectedPieceTiles n a b (p i)).image t :=
    sosPeriodicStackCoverSliceShift_tiles h C v i
  have hret (i) : i ∈ retainedRows p L ↔ e i ∈ retainedRows q L := by
    rw [sosSmallLocality_retained_iff_projectedCard p L B.historyLength_gt_one
      (sosStackCoverActualPieceRow_injective h C),
      sosSmallLocality_retained_iff_projectedCard q L B.historyLength_gt_one
      (sosStackCoverActualPieceRow_injective h' C'), hp, Finset.card_image_of_injective _ t.injective]
  have hrow (i) (J K : StraightRow) (hi : p i = .inr J) (hk : q (e i) = .inr K)
      (s : PeriodicTile n a b) :
      t s ∈ projectedTube n a b (surfacePlaquetteImage φ'.1) K R ↔
        s ∈ projectedTube n a b (surfacePlaquetteImage φ.1) J R := by
    have hJ := sosStackCoverActualPieceRow_subset h C i J hi
    have hK := sosStackCoverActualPieceRow_subset h' C' (e i) K hk
    have hp' := hp i
    rw [hi, hk] at hp'
    have ht : K.tiles.image (projectPeriodicTile n a b) =
        (translatedRow (-diagProj v) J).tiles.image (projectPeriodicTile n a b) := by
      rw [translatedRow_project]
      ext x
      have hx := congrArg (fun F : Finset (PeriodicTile n a b) => x ∈ F) hp'
      simpa only [projectedPieceTiles, Finset.mem_image] using Iff.of_eq hx
    have htube := sosSmallLocality_projectedTube_eq_of_tileImage_eq
      (physicalFootprintReference φ' hφ') K (translatedRow (-diagProj v) J) R
      hK (translatedRow_in_reference hφ v J hJ) (by
        ext x
        simpa only [Finset.mem_image] using
          Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => x ∈ F) ht))
    change projectedTube n a b (surfacePlaquetteImage φ'.1) K R =
      projectedTube n a b (surfacePlaquetteImage φ'.1) (translatedRow (-diagProj v) J) R at htube
    rw [htube]
    exact projectedTube_shift_iff hφ v J R s
  apply Finset.coe_injective
  rw [Finset.coe_image, sosEnlargedComponentPattern_eq_periodicStackEnlargement_of_lowExcess B h C
      (lt_of_not_ge hh),
    sosEnlargedComponentPattern_eq_periodicStackEnlargement_of_lowExcess B h' C' hl']
  exact stackEnlargement_shift t (surfacePlaquetteImage φ.1) (surfacePlaquetteImage φ'.1)
    P P' p q e L R hP hp hret hrow

end
end TiltedIsing.Impl.Transfer
end
