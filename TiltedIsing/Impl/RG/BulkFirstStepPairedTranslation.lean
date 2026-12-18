-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepReindex
public import TiltedIsing.Impl.RG.BulkFirstStepCoefficientTranslation
public import TiltedIsing.Impl.RG.FirstIntegrationPatternTranslation
import TiltedIsing.Impl.Lozenge.SurfaceToPeriodicMatching
import Mathlib.Tactic

/-! # Translation preserves the signed paired insertion

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Canonical edge enumerations need not commute with
translation. Whole black–white pairs do commute, so the physical
insertion is unchanged by the permutation of these pairs. This keeps
the complex sign, rather than only the absolute value.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- Translation of the finite edge carrier follows from the source's
set-valued translation relation. -/
theorem firstBulkPlanarEdges_translate (P P' : RGPlanarPattern) (z : HexCoord)
    (h : P'.1.1 = rgTranslatePlanarEdge z '' P.1.1) :
    rgPlanarPatternEdges P' = (rgPlanarPatternEdges P).image (rgTranslatePlanarEdge z) := by
  ext e
  simpa only [rgPlanarPatternEdges,Set.Finite.mem_toFinset,Finset.mem_image,Set.mem_image] using
    Set.ext_iff.mp h e

/-- Reorienting to black–white coordinates commutes with translation. -/
theorem firstBulkOrientEdge_translate (z : HexCoord) (e : HexVertex × HexVertex) :
    firstNodeOrientEdge (rgTranslatePlanarEdge z e) =
      firstIntegrationEdgeTranslate z (firstNodeOrientEdge e) := by
  unfold firstNodeOrientEdge rgTranslatePlanarEdge
  rw [edgeOrientation_translateSurfaceEdge]
  have hb : tileBlackAnchor (translateHex z e.1,translateHex z e.2) =
      tileBlackAnchor e + z := by
    unfold tileBlackAnchor
    cases he : e.1.2 <;> simp [translateHex,he]
  rw [hb,selectedPatch_neighbor_translate]
  rfl

/-- The actual selected-pattern edges, before any patch selection,
translate as a finite partial matching. -/
theorem firstBulkNodePatternEdges_translate (P P' : RGPlanarPattern) (z : HexCoord)
    (h : P'.1.1 = rgTranslatePlanarEdge z '' P.1.1) :
    (firstNodePattern P').edges =
      (firstNodePattern P).edges.image (firstIntegrationEdgeTranslate z) := by
  change (rgPlanarPatternEdges P').image firstNodeOrientEdge = _
  rw [firstBulkPlanarEdges_translate P P' z h]
  simp only [firstNodePattern,Finset.image_image,Function.comp_def,
    firstBulkOrientEdge_translate]

/-- Whole pairs of vectors commute in any complex exterior algebra. -/
theorem firstBulkExteriorPairs_commute {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (u v w z : Y) :
    Commute (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v)
      (ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ z) := by
  have ha (a b : Y) : ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b =
      -(ExteriorAlgebra.ι ℂ b * ExteriorAlgebra.ι ℂ a) :=
    eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap a b)
  have hp (a : Y) : Commute (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v)
      (ExteriorAlgebra.ι ℂ a) := by
    change (_ * _) * _ = _ * (_ * _)
    rw [mul_assoc,ha v a,mul_neg,← mul_assoc,ha u a,neg_mul,neg_neg,mul_assoc]
  exact (hp w).mul_right (hp z)

/-- The true paired insertion, for arbitrary vector-valued physical
fields, is translation covariant. No ordering of the edge set is
assumed to be compatible with translation. -/
theorem firstBulkPlanarPairedInsertion_translate
    (P P' : RGPlanarPattern) (z : HexCoord)
    (h : P'.1.1 = rgTranslatePlanarEdge z '' P.1.1)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (v : HexVertex → Y) :
    ((firstTreePlanarWord P').map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod =
      ((firstTreePlanarWord P).map
        (fun x => ExteriorAlgebra.ι ℂ (v (translateHex z x)))).prod := by
  let pair := fun e : HexCoord × HexCoord =>
    ExteriorAlgebra.ι ℂ (v (blackVertex e.1)) *
      ExteriorAlgebra.ι ℂ (v (whiteVertex e.2))
  have hp : ((firstNodePattern P').edges.toList).Perm
      (((firstNodePattern P).edges.toList).map (firstIntegrationEdgeTranslate z)) := by
    apply List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_ |>.mpr
    · intro e
      simp only [Finset.mem_toList,List.mem_map]
      rw [firstBulkNodePatternEdges_translate P P' z h]
      simp
    · exact (Finset.nodup_toList _).map (firstIntegrationEdgeTranslate_injective z)
  have he := (hp.map pair).prod_eq' (List.pairwise_iff_get.mpr (by
    intro i j hij
    simp only [List.get_eq_getElem,List.getElem_map]
    dsimp only [pair]
    exact firstBulkExteriorPairs_commute _ _ _ _))
  simpa [firstTreePlanarWord,List.map_flatMap,List.flatMap, List.prod_flatten,List.map_map,
    pair,Function.comp_def,firstIntegrationEdgeTranslate,translateHex,
    blackVertex,whiteVertex] using he

/-- The true paired insertion, for arbitrary vector-valued physical
fields, is translation covariant. No ordering of the edge set is
assumed to be compatible with translation. -/
theorem firstBulkPlanarSourceInsertion_translate
    (P P' : RGPlanarPattern) (z : HexCoord)
    (h : P'.1.1 = rgTranslatePlanarEdge z '' P.1.1)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (v : HexVertex → Y) :
    ((firstTreePlanarSourceWord P').map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod =
      ((firstTreePlanarSourceWord P).map
        (fun x => ExteriorAlgebra.ι ℂ (v (translateHex z x)))).prod := by
  let pair := fun e : HexCoord × HexCoord =>
    ExteriorAlgebra.ι ℂ (v (whiteVertex e.2)) *
      ExteriorAlgebra.ι ℂ (v (blackVertex e.1))
  have hp : ((firstNodePattern P').edges.toList).Perm
      (((firstNodePattern P).edges.toList).map (firstIntegrationEdgeTranslate z)) := by
    apply List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_ |>.mpr
    · intro e
      simp only [Finset.mem_toList,List.mem_map]
      rw [firstBulkNodePatternEdges_translate P P' z h]
      simp
    · exact (Finset.nodup_toList _).map (firstIntegrationEdgeTranslate_injective z)
  have he := (hp.map pair).prod_eq' (List.pairwise_iff_get.mpr (by
    intro i j hij
    simp only [List.get_eq_getElem,List.getElem_map]
    dsimp only [pair]
    exact firstBulkExteriorPairs_commute _ _ _ _))
  simpa [firstTreePlanarSourceWord,List.map_flatMap,List.flatMap, List.prod_flatten,List.map_map,
    pair,Function.comp_def,firstIntegrationEdgeTranslate,translateHex,
    blackVertex,whiteVertex] using he

end TiltedIsing.Impl.RG
