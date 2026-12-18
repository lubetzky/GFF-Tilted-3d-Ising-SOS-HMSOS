-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationAnchoring
public import TiltedIsing.Impl.RG.SelectedPatchPatternSupport
import Mathlib.Tactic

/-! # Translation of the actual finite monomial support

§5.3 [`sec:first-integration`]. Translation transports the real covered region and its
fatness decomposition, not just an abstract set with the same size.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Simultaneous translation of the black and white endpoints. -/
@[expose] def firstIntegrationEdgeTranslate (a : HexCoord) (e : HexCoord × HexCoord) :=
  (e.1+a,e.2+a)

theorem firstIntegrationEdgeTranslate_injective (a : HexCoord) :
    Function.Injective (firstIntegrationEdgeTranslate a) := by
  intro e f h
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h))
    (add_right_cancel (congrArg Prod.snd h))

/-- Translation on the disjoint-dimer carrier used for a fat monomial. -/
@[expose] def SelectedPatchPattern.translate (P : SelectedPatchPattern) (a : HexCoord) :
    SelectedPatchPattern where
  edges := P.edges.image (firstIntegrationEdgeTranslate a)
  adjacent := by
    intro e he
    obtain ⟨e,heE,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨r,hr⟩ := (honeycomb_adj_black_iff e.1 _).mp (P.adjacent e heE)
    apply (honeycomb_adj_black_iff (e.1+a) _).mpr
    refine ⟨r,?_⟩
    have hw : e.2 = honeycombNeighborCoord e.1 r := congrArg Prod.fst hr
    change whiteVertex (e.2+a) = whiteVertex (honeycombNeighborCoord (e.1+a) r)
    rw [hw,selectedPatch_neighbor_translate]
  black_unique := by
    intro e he f hf h
    obtain ⟨e,heE,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f,hfE,rfl⟩ := Finset.mem_image.mp hf
    exact congrArg (firstIntegrationEdgeTranslate a)
      (P.black_unique e heE f hfE (add_right_cancel h))
  white_unique := by
    intro e he f hf h
    obtain ⟨e,heE,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f,hfE,rfl⟩ := Finset.mem_image.mp hf
    exact congrArg (firstIntegrationEdgeTranslate a)
      (P.white_unique e heE f hfE (add_right_cancel h))

 theorem firstIntegrationPattern_translate_card (P : SelectedPatchPattern) (a : HexCoord) :
    (P.translate a).edges.card = P.edges.card :=
  Finset.card_image_of_injective _ (firstIntegrationEdgeTranslate_injective a)

 theorem firstIntegrationPattern_translate_black (P : SelectedPatchPattern) (a : HexCoord) :
    (P.translate a).black = P.black.image (fun x => x+a) := by
  simp [SelectedPatchPattern.black,SelectedPatchPattern.translate,Finset.image_image,
    Function.comp_def,firstIntegrationEdgeTranslate]

 theorem firstIntegrationPattern_translate_white (P : SelectedPatchPattern) (a : HexCoord) :
    (P.translate a).white = P.white.image (fun x => x+a) := by
  simp [SelectedPatchPattern.white,SelectedPatchPattern.translate,Finset.image_image,
    Function.comp_def,firstIntegrationEdgeTranslate]

 theorem firstIntegrationPattern_translate_tiles (P : SelectedPatchPattern) (a : HexCoord) :
    (P.translate a).tiles = P.tiles.image (translatedEdge a) := by
  simp [SelectedPatchPattern.tiles,SelectedPatchPattern.translate,Finset.image_image,
    Function.comp_def,firstIntegrationEdgeTranslate,translatedEdge,translateHex,blackVertex,whiteVertex]

/-- The true closed covered region is translated, including all tile sides. -/
theorem firstIntegrationPattern_translate_region (P : SelectedPatchPattern) (a : HexCoord) :
    coveredRegion ((P.translate a).tiles : Set _) =
      (fun x => x+realHex a) '' coveredRegion (P.tiles : Set _) := by
  rw [firstIntegrationPattern_translate_tiles]
  ext x
  constructor
  · intro hx
    obtain ⟨_,he,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨e,heE,rfl⟩ := Finset.mem_image.mp he
    refine ⟨x-realHex a,Set.mem_iUnion₂.mpr ⟨e,heE,?_⟩,sub_add_cancel _ _⟩
    exact (lozengeRegion_translate_mem a e _).mp (by simpa using hx)
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨e,he,hy⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨translatedEdge a e,Finset.mem_image.mpr ⟨e,he,rfl⟩,
      (lozengeRegion_translate_mem a e y).mpr hy⟩

 theorem firstIntegrationPattern_translate_fat (P : SelectedPatchPattern) (a : HexCoord)
    (ε R : {r : ℝ // 0 < r}) (h : IsFat (coveredRegion (P.tiles : Set _)) ε R) :
    IsFat (coveredRegion ((P.translate a).tiles : Set _)) ε R := by
  rw [firstIntegrationPattern_translate_region]
  exact firstIntegration_isFat_image_add h _

end TiltedIsing.Impl.RG
