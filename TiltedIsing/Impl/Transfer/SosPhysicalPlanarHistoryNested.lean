-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryFinitePatch

/-! # One complete SOS history in two radius charts

The intrinsic finite history at a retained component agrees in any two
radius charts retaining the same planar pattern. This compares the whole
two-stage history before observing or normalizing its marks.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance nestedChartTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) :=
  Classical.decEq _

/-- The actual copy of a complete contributing history in a radius chart.
Its inverse lifts the quotient history to the common physical lift. -/
def SosPhysicalRadiusHistoryChart.componentEquiv
    {n a b : ℕ+} {β ρ : ℝ} {center : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (C : SosPhysicalRadiusHistoryChart φ β ρ center)
    (hφ : IsMonotoneSurface φ.val) (B : SosEnlargedCoefficientScales n a b β)
    (P : Finset (HexVertex × HexVertex)) (hP : P ⊆ C.tiles) :
    SosPlanarContributingHistory (planarHistory_reference φ hφ) β P ≃
      SosPeriodicContributingHistory B φ hφ (P.image (projectPeriodicTile n a b)) :=
  C.geometry.contributingEquiv φ hφ β B P (fun _ he => C.inReference (hP he))
    (fun q hq => C.box q ⟨hq.1, hP hq.2⟩) B.historyLength_gt_one B.radiusLower
    center (ρ+1) (fun t ht => C.bounded t (hP ht)) C.large

/-- Lifting one actual complete periodic component by two cutoffs gives
identical intrinsic histories whenever both cutoffs retain its pattern.
Both copies live on the same original reference. -/
theorem sosPhysicalRadiusHistoryChart_lift_eq_of_commonPattern
    {n a b : ℕ+} {β ρ₁ ρ₂ : ℝ} {center₁ center₂ : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.val)
    (B : SosEnlargedCoefficientScales n a b β)
    (C₁ : SosPhysicalRadiusHistoryChart φ β ρ₁ center₁)
    (C₂ : SosPhysicalRadiusHistoryChart φ β ρ₂ center₂)
    (P : Finset (HexVertex × HexVertex)) (hP₁ : P ⊆ C₁.tiles) (hP₂ : P ⊆ C₂.tiles)
    (h : SosPeriodicContributingHistory B φ hφ (P.image (projectPeriodicTile n a b))) :
    (C₁.componentEquiv hφ B P hP₁).symm h =
      (C₂.componentEquiv hφ B P hP₂).symm h := by
  let e₁ := C₁.componentEquiv hφ B P hP₁
  let e₂ := C₂.componentEquiv hφ B P hP₂
  apply sosPlanarContributingHistories_eq_of_boxCopies φ hφ B.radiusLower P C₁.geometry C₂.geometry
    (fun q hq => C₁.box q ⟨hq.1, hP₁ hq.2⟩) (fun q hq => C₂.box q ⟨hq.1, hP₂ hq.2⟩)
  change (e₁ (e₁.symm h)).val = (e₂ (e₂.symm h)).val
  rw [e₁.apply_symm_apply, e₂.apply_symm_apply]

/-- For the same periodic reference, the exact tile windows are nested
in their covering radii, including the entire-triangle boundary test. -/
theorem sosPhysicalRadiusHistoryChart_tiles_subset
    {n a b : ℕ+} {β ρ₁ ρ₂ : ℝ} {center : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.val)
    (C₁ : SosPhysicalRadiusHistoryChart φ β ρ₁ center)
    (C₂ : SosPhysicalRadiusHistoryChart φ β ρ₂ center) (hρ : ρ₁ ≤ ρ₂) :
    C₁.tiles ⊆ C₂.tiles :=
  sosRadiusPlanarCharts_nested φ hφ center hρ C₁.tiles C₂.tiles C₁.inReference C₂.inReference
    C₁.projects C₂.projects C₁.bounded C₂.bounded (by linarith [C₂.tileMargin])

end
end TiltedIsing.Impl.Transfer
end
