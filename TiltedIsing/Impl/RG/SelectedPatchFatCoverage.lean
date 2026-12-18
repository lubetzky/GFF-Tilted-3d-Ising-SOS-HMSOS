-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchFatGrid
import Mathlib.Tactic

/-! # Full-cell coverage of a geometrically fat partial pattern

Lemma 5.4 [`lem:fat-coverage`]. The fatness hypothesis is the geometric
predicate, not a replacement discrete coverage assumption.
-/

public section
open Classical MeasureTheory Set
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Explicit deficit bound from the source fatness decomposition. -/
theorem selectedPatch_fullGrid_deficit_le_of_fat
    (L : ℕ+) (P : Finset (HexVertex × HexVertex))
    (hP : ∀ e ∈ P, honeycomb.Adj e.1 e.2)
    (hdisj : ∀ e ∈ P, ∀ f ∈ P,
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f)
    (ε R : {r : ℝ // 0 < r}) (hLR : 64*(L : ℝ) ≤ R.val)
    (hfat : IsFat (coveredRegion (P : Set _)) ε R) :
    ((triangleSupport P \ selectedPatchFullGrid L (triangleSupport P)).card : ℝ) ≤
      (64*ε.val+166400*(L : ℝ)/R.val)*P.card := by
  obtain ⟨A,B,hdecomp,⟨centers,rfl⟩,harea⟩ := hfat
  let C := diagonalEuclidean '' centers
  have hC : diagonalEuclidean ⁻¹' C = centers :=
    Set.preimage_image_eq centers diagonalEuclidean_injective
  have he : diagonalEuclidean ⁻¹' ballUnion C R.val = triangularBallUnion centers R.val := by
    rw [preimage_ballUnion,hC]
  apply selectedPatch_grid_deficit_le_of_core L P hP hdisj C R.val R.property hLR B ε.val ε.property.le
  · simpa only [he] using hdecomp
  · exact harea

/-- The source order of parameter choices: after the square size and
the desired missed fraction, choose geometric fatness parameters. -/
theorem selectedPatch_fullGrid_coverage_parameters (η : ℝ) (hη : 0 < η) (L : ℕ+) :
    ∃ ε R : {r : ℝ // 0 < r}, ∀ P : Finset (HexVertex × HexVertex),
      (∀ e ∈ P, honeycomb.Adj e.1 e.2) →
      (∀ e ∈ P, ∀ f ∈ P,
        (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f) →
      IsFat (coveredRegion (P : Set _)) ε R →
      ((triangleSupport P \ selectedPatchFullGrid L (triangleSupport P)).card : ℝ) ≤ η*P.card := by
  have hL : (0 : ℝ) < L := by exact_mod_cast L.pos
  let r := 64*(L : ℝ)+332800*(L : ℝ)/η
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨⟨η/128,by positivity⟩,⟨r,hr⟩,?_⟩
  intro P hP hdisj hfat
  have hLR : 64*(L : ℝ) ≤ r := by
    have h : 0 ≤ 332800*(L : ℝ)/η := by positivity
    dsimp [r]
    linarith
  have hb := selectedPatch_fullGrid_deficit_le_of_fat L P hP hdisj _ _ hLR hfat
  have hcoef : 64*(η/128)+166400*(L : ℝ)/r ≤ η := by
    have hprod : 332800*(L : ℝ) ≤ η*r := by
      dsimp [r]
      field_simp
      nlinarith
    have hdiv : 166400*(L : ℝ)/r ≤ η/2 := (div_le_iff₀ hr).mpr (by nlinarith)
    linarith
  exact hb.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg P.card))

theorem selectedPatchGridSquare_zero_eq_cellTriangles (L : ℕ+) (q : HexCoord) :
    selectedPatchGridSquare L 0 q = cellTriangles L q := by
  ext v
  rw [mem_selectedPatchGridSquare]
  simp only [cellTriangles,Finset.mem_product,Finset.mem_Ico,Finset.mem_univ,and_true,
    Prod.fst_zero,Prod.snd_zero,zero_add]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,by nlinarith⟩⟩
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

/-- Identify the constructed finite candidate grid with the geometric
full-cell grid, rather than comparing unrelated coverage objects. -/
theorem selectedPatch_completeGrid_zero_eq_fullGrid (L : ℕ+) (V : Finset HexVertex) :
    (selectedPatchCompleteGrid L 0 V).biUnion (selectedPatchGridSquare L 0) =
      selectedPatchFullGrid L V := by
  ext v
  rw [selectedPatch_completeGrid_membership,selectedPatchFullGrid_mem]
  have he : selectedPatchGridIndex L 0 v = supportCell L v := by
    simp [selectedPatchGridIndex,supportCell]
  rw [he,selectedPatchGridSquare_zero_eq_cellTriangles]

end TiltedIsing.Impl.RG
