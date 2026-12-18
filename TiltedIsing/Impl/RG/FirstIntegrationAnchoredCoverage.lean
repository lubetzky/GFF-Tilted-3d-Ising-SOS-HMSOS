-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationPatternTranslation
import Mathlib.Tactic

/-! # Fat coverage for every grid origin

§5.3 [`sec:first-integration`]. The parameters are uniform in the origin, so the
lexicographically prescribed anchor may be chosen after the support.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

 theorem firstIntegrationPattern_translate_support (P : SelectedPatchPattern) (a : HexCoord) :
    triangleSupport (P.translate a).tiles =
      (triangleSupport P.tiles).image (translateHex a) := by
  rw [firstIntegrationPattern_translate_tiles]
  ext v
  simp only [triangleSupport,Finset.mem_biUnion,Finset.mem_image,Finset.mem_insert,
    Finset.mem_singleton,translatedEdge]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,hv⟩
    rcases hv with rfl | rfl
    · exact ⟨e.1,⟨e,he,Or.inl rfl⟩,rfl⟩
    · exact ⟨e.2,⟨e,he,Or.inr rfl⟩,rfl⟩
  · rintro ⟨u,⟨e,he,hu⟩,rfl⟩
    exact ⟨(translateHex a e.1,translateHex a e.2),⟨e,he,rfl⟩,
      hu.elim (fun h => Or.inl (congrArg (translateHex a) h))
        (fun h => Or.inr (congrArg (translateHex a) h))⟩

/-- The full-grid deficit at an arbitrary origin is the zero-origin
deficit of the actual translated pattern. -/
theorem firstIntegration_grid_deficit_recenter (L : ℕ+) (o : HexCoord)
    (P : SelectedPatchPattern) :
    (triangleSupport P.tiles \
      (selectedPatchCompleteGrid L o (triangleSupport P.tiles)).biUnion
        (selectedPatchGridSquare L o)).card =
    (triangleSupport (P.translate (-o)).tiles \
      (selectedPatchCompleteGrid L 0 (triangleSupport (P.translate (-o)).tiles)).biUnion
        (selectedPatchGridSquare L 0)).card := by
  have h := selectedPatchCompleteGrid_deficit_translate L o (-o) (triangleSupport P.tiles)
  simpa only [add_neg_cancel,← firstIntegrationPattern_translate_support] using h.symm

/-- Parameter choice uniform over all grid origins. In particular it
applies to the source's support-dependent lexicographic anchor. -/
theorem firstIntegration_grid_coverage_parameters (η : ℝ) (hη : 0 < η) (L : ℕ+) :
    ∃ ε R : {r : ℝ // 0 < r}, ∀ (P : SelectedPatchPattern) (o : HexCoord),
      IsFat (coveredRegion (P.tiles : Set _)) ε R →
      ((triangleSupport P.tiles \
        (selectedPatchCompleteGrid L o (triangleSupport P.tiles)).biUnion
          (selectedPatchGridSquare L o)).card : ℝ) ≤ η*P.edges.card := by
  obtain ⟨ε,R,hcov⟩ := selectedPatch_fullGrid_coverage_parameters η hη L
  refine ⟨ε,R,fun P o hfat => ?_⟩
  rw [firstIntegration_grid_deficit_recenter]
  have h := hcov (P.translate (-o)).tiles
    (selectedPatchPattern_tiles_adjacent _) (selectedPatchPattern_tiles_disjoint _)
    (firstIntegrationPattern_translate_fat P (-o) ε R hfat)
  rw [selectedPatchPattern_tiles_card,firstIntegrationPattern_translate_card] at h
  simpa only [← selectedPatch_completeGrid_zero_eq_fullGrid] using h

/-- Exact grid area identity at any origin. -/
theorem firstIntegration_grid_deficit_identity (L : ℕ+) (P : SelectedPatchPattern)
    (o : HexCoord) :
    let V := selectedPatchAmbientVertices P.black P.white
    let Q := selectedPatchCompleteGrid L o V
    ((V \ Q.biUnion (selectedPatchGridSquare L o)).card : ℝ) =
      2*((P.edges.card : ℝ)-(L : ℝ)^2*Q.card) := by
  dsimp only
  let V := selectedPatchAmbientVertices P.black P.white
  let Q := selectedPatchCompleteGrid L o V
  have hsub : Q.biUnion (selectedPatchGridSquare L o) ⊆ V :=
    selectedPatchRetainedGrid_subset L o V (selectedPatchGridCandidates L o V)
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [selectedPatch_completeGrid_card] at hc
  have hv : V.card = 2*P.edges.card := by
    change (selectedPatchAmbientVertices P.black P.white).card = _
    rw [← selectedPatchPattern_triangleSupport P,selectedPatchPattern_triangleSupport_card]
  rw [hv] at hc
  have hc' := congrArg (fun z : ℕ => (z : ℝ)) hc
  push_cast at hc'
  change ((V \ Q.biUnion (selectedPatchGridSquare L o)).card : ℝ) = _
  nlinarith

end TiltedIsing.Impl.RG
