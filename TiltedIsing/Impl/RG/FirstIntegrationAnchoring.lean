-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchGridComplete
public import TiltedIsing.Impl.RG.SelectedPatchFatCoverage
public import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes
import Mathlib.Tactic

/-! # Translation covariance of the complete anchored patch grid

§5.3 [`sec:first-integration`] prescribes the lexicographically first support coordinate.
These results concern the literal complete grid and its uncovered vertices,
including boundary vertices, rather than an independently chosen grid.
-/

public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

 theorem firstIntegration_translateHex_injective (a : HexCoord) :
    Function.Injective (translateHex a) := by
  intro v w h
  have h₁ : v.1+a = w.1+a := congrArg Prod.fst h
  have h₂ : v.2 = w.2 := by
    simpa only [translateHex] using congrArg (fun z : HexVertex => z.2) h
  exact Prod.ext (add_right_cancel h₁) h₂

 theorem firstIntegration_translateHex_surjective (a : HexCoord) :
    Function.Surjective (translateHex a) := by
  intro v
  exact ⟨(v.1-a,v.2),by simp [translateHex]⟩

/-- The whole retained square is translated, so retention commutes with
translation of the support and the anchor. -/
theorem selectedPatchCompleteGrid_translate (L : ℕ+) (o a : HexCoord)
    (V : Finset HexVertex) :
    selectedPatchCompleteGrid L (o+a) (V.image (translateHex a)) =
      selectedPatchCompleteGrid L o V := by
  have hc : selectedPatchGridCandidates L (o+a) (V.image (translateHex a)) =
      selectedPatchGridCandidates L o V := by
    simp only [selectedPatchGridCandidates,Finset.image_image,Function.comp_def,
      selectedPatchGridIndex_translate]
  have hs (q : HexCoord) :
      selectedPatchGridSquare L (o+a) q ⊆ V.image (translateHex a) ↔
        selectedPatchGridSquare L o q ⊆ V := by
    constructor
    · intro h v hv
      have hv' := h ((selectedPatchGridSquare_translate L o q a v).mpr hv)
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hv'
      exact firstIntegration_translateHex_injective a he ▸ hw
    · intro h v hv
      obtain ⟨w,rfl⟩ := firstIntegration_translateHex_surjective a v
      exact Finset.mem_image.mpr ⟨w,h ((selectedPatchGridSquare_translate L o q a w).mp hv),rfl⟩
  simp only [selectedPatchCompleteGrid,selectedPatchRetainedGrid,hc,hs]

/-- The retained vertex set itself, not just its cardinality, translates. -/
theorem selectedPatchCompleteGrid_union_translate (L : ℕ+) (o a : HexCoord)
    (V : Finset HexVertex) :
    (selectedPatchCompleteGrid L (o+a) (V.image (translateHex a))).biUnion
      (selectedPatchGridSquare L (o+a)) =
        ((selectedPatchCompleteGrid L o V).biUnion (selectedPatchGridSquare L o)).image
          (translateHex a) := by
  rw [selectedPatchCompleteGrid_translate]
  ext v
  obtain ⟨w,rfl⟩ := firstIntegration_translateHex_surjective a v
  simp only [Finset.mem_biUnion,selectedPatchGridSquare_translate,
    Finset.mem_image,firstIntegration_translateHex_injective a |>.eq_iff,exists_eq_right]

/-- Exactly the same uncovered vertices are counted after translation. -/
theorem selectedPatchCompleteGrid_deficit_translate (L : ℕ+) (o a : HexCoord)
    (V : Finset HexVertex) :
    ((V.image (translateHex a)) \
      (selectedPatchCompleteGrid L (o+a) (V.image (translateHex a))).biUnion
        (selectedPatchGridSquare L (o+a))).card =
      (V \ (selectedPatchCompleteGrid L o V).biUnion (selectedPatchGridSquare L o)).card := by
  rw [selectedPatchCompleteGrid_union_translate,
    ← Finset.image_sdiff _ _ (firstIntegration_translateHex_injective a),
    Finset.card_image_of_injective _ (firstIntegration_translateHex_injective a)]

/-- Canonical retained grid for a nonempty monomial support, as in
§5.3 [`sec:first-integration`]. Empty supports have no patches. -/
@[expose] noncomputable def firstIntegrationAnchoredGrid (L : ℕ+)
    (V : Finset HexVertex) : Finset HexCoord :=
  if h : V.Nonempty then selectedPatchCompleteGrid L (selectedPatchAnchor V h) V else ∅

/-- The canonical indices are unchanged by lattice translation. Thus
fixed tie-breaking on the indices is also translation covariant. -/
theorem firstIntegrationAnchoredGrid_translate (L : ℕ+) (V : Finset HexVertex)
    (a : HexCoord) :
    firstIntegrationAnchoredGrid L (V.image (translateHex a)) =
      firstIntegrationAnchoredGrid L V := by
  by_cases hV : V.Nonempty
  · rw [firstIntegrationAnchoredGrid,firstIntegrationAnchoredGrid,
      dif_pos (hV.image _),dif_pos hV]
    rw [selectedPatchAnchor_translate V hV a,selectedPatchCompleteGrid_translate]
  · have he : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
    simp [he,firstIntegrationAnchoredGrid]

/-- Lebesgue area is preserved by every real diagonal translation. -/
theorem firstIntegration_diagonalArea_image_add (A : Set DiagonalPoint) (a : DiagonalPoint) :
    diagonalArea ((fun x => x+a) '' A) = diagonalArea A := by
  have he : (fun x => x+a) '' A = (fun x => x-a) ⁻¹' A := by
    ext x
    simp only [Set.mem_image,Set.mem_preimage]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x-a,hx,sub_add_cancel _ _⟩
  rw [diagonalArea,he]
  simp only [sub_eq_add_neg,measure_preimage_add_right]
  rfl

/-- The source geometric fatness predicate is invariant under a real
translation; both its ball core and its area remainder are transported. -/
theorem firstIntegration_isFat_image_add {W : Set DiagonalPoint}
    {ε R : {r : ℝ // 0 < r}} (h : IsFat W ε R) (a : DiagonalPoint) :
    IsFat ((fun x => x+a) '' W) ε R := by
  obtain ⟨A,B,hW,⟨C,rfl⟩,harea⟩ := h
  have hball : (fun x => x+a) '' triangularBallUnion C R.val =
      triangularBallUnion ((fun x => x+a) '' C) R.val := by
    ext x
    constructor
    · rintro ⟨y,⟨c,hc,hy⟩,rfl⟩
      refine ⟨c+a,⟨c,hc,rfl⟩,?_⟩
      simpa [triangularBall,triangularDistanceSq] using hy
    · rintro ⟨_,⟨c,hc,rfl⟩,hx⟩
      refine ⟨x-a,⟨c,hc,?_⟩,sub_add_cancel _ _⟩
      simpa [triangularBall,triangularDistanceSq,sub_eq_add_neg,add_assoc] using hx
  refine ⟨triangularBallUnion ((fun x => x+a) '' C) R.val,
    (fun x => x+a) '' B,?_,⟨(fun x => x+a) '' C,rfl⟩,?_⟩
  · rw [hW,Set.image_union,hball]
  · simpa only [firstIntegration_diagonalArea_image_add] using harea

end TiltedIsing.Impl.RG
