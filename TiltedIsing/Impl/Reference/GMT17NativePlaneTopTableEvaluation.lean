-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSigns
public import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import TiltedIsing.Impl.Reference.GMT17NativePlaneSampling
import all TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import Mathlib.Tactic

/-! # Evaluation of two of the signed displacement tables

The kinetic table evaluates to the normalized top-shell mass with
coefficient -1/8. The one-cross part of the two-plaquette table
vanishes after grouping by displacements. These evaluations retain
the signed table convention.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter MeasureTheory

private theorem planeTopLine_neg (x : Position) (γ : Fin 4) :
    planeCovariance 0 0 (-x, γ) (0, γ) = -planeCovariance 0 0 (x, γ) (0, γ) := by
  have he : planeCovariance 0 0 (-x, γ) (0, γ) = planeCovariance 0 0 (0, γ) (x, γ) := by
    simp only [planeCovariance, ite_true, Prod.mk_sub_mk, sub_zero, zero_sub]
  rw [he]
  exact planeCovariance_skew_of_norm_lt_one 0 (by simp : ‖(0 : ℂ)‖ < 1) (0, γ) (x, γ)

/-- Reversing a physical displacement reverses the top-shell line.
Both coordinate parities are preserved by the reversal. -/
theorem planeTopPhysicalLine_neg (x : Position) :
    planeTopPhysicalLine (-x) = -planeTopPhysicalLine x := by
  rw [planeTopPhysicalLine_eq_chiral_pair, planeTopPhysicalLine_eq_chiral_pair]
  dsimp only [Prod.fst_neg, Prod.snd_neg]
  have h₁ : (-x.1) % 2 = x.1 % 2 := by omega
  have h₂ : (-x.2) % 2 = x.2 % 2 := by omega
  simp only [h₁, h₂, planeTopLine_neg]
  split_ifs <;> ring

/-- The one-plaquette kinetic displacement table, including the bare
plaquette factor, is minus one eighth of the normalized top-shell mass. -/
theorem topKineticSignTable_integral :
    (-1 / 16 : ℂ) * (topKineticSignTable.map (fun dc =>
      (dc.2 : ℂ) * planeTopPhysicalLine dc.1)).sum =
      (-1 / 8 : ℂ) * (((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, (shellLift 0 p : ℂ)) := by
  rw [topKineticSignTable_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_neg, Int.cast_one]
  have hneg : planeTopPhysicalLine (-1, 0) = -planeTopPhysicalLine e₁ := planeTopPhysicalLine_neg e₁
  rw [hneg, planeTopPhysicalLine_e₁]
  ring

/-- The grouped one-cross table contributes zero against any
displacement-dependent line product. -/
theorem topSingleCrossSignTable_sum (L : Position × Position → ℂ) :
    (topSingleCrossSignTable.map (fun dc => (dc.2 : ℂ) * L dc.1)).sum = 0 := by
  simp [topSingleCrossSignTable_eq]

private theorem planeTopLine_interchange_reflectY (x : Position) (γ : Fin 4) :
    planeCovariance 0 0 (reflectY x, interchangeChiralities γ)
      (0, interchangeChiralities γ) = planeCovariance 0 0 (x, γ) (0, γ) := by
  have hz : ‖(0 : ℂ)‖ < 1 := by simp
  refine tendsto_nhds_unique (finiteCovariance_tendsto_plane 0 hz _ _)
    ((finiteCovariance_tendsto_plane 0 hz (x, γ) (0, γ)).congr fun n => ?_)
  exact (finiteCovariance_interchangeChiralities_reflectY n 0 0 (x, γ) (0, γ)).symm

/-- For odd-even displacements, reflecting the even coordinate
preserves the summed original-field line. -/
theorem planeTopPhysicalLine_reflectY_of_horizontal (x : Position)
    (hx : x.1 % 2 = 1 ∧ x.2 % 2 = 0) :
    planeTopPhysicalLine (reflectY x) = planeTopPhysicalLine x := by
  have hr : (reflectY x).1 % 2 = 1 ∧ (reflectY x).2 % 2 = 0 := by
    change x.1 % 2 = 1 ∧ (-x.2) % 2 = 0
    omega
  rw [planeTopPhysicalLine_eq_chiral_pair, planeTopPhysicalLine_eq_chiral_pair]
  simp only [ite_eq_left hr, ite_eq_left hx]
  have h₀ : planeCovariance 0 0 (reflectY x, 1) (0, 1) = planeCovariance 0 0 (x, 0) (0, 0) :=
    planeTopLine_interchange_reflectY x 0
  have h₁ : planeCovariance 0 0 (reflectY x, 0) (0, 0) = planeCovariance 0 0 (x, 1) (0, 1) :=
    planeTopLine_interchange_reflectY x 1
  rw [h₀, h₁, add_comm]

/-- The horizontal sextic displacement table reduces to the
difference between a displaced line and its nearest-neighbor value. -/
theorem topSexticSignTable_horizontal_sum :
    (topSexticSignTable.map (fun dc => (dc.2 : ℂ) * planeTopPhysicalLine dc.1)).sum =
      32 * (planeTopPhysicalLine (1, 2) - planeTopPhysicalLine (1, 0)) := by
  have h₁ : planeTopPhysicalLine (-1, 0) = -planeTopPhysicalLine (1, 0) :=
    planeTopPhysicalLine_neg (1, 0)
  have h₂ : planeTopPhysicalLine (-1, -2) = -planeTopPhysicalLine (1, 2) :=
    planeTopPhysicalLine_neg (1, 2)
  have h₃ : planeTopPhysicalLine (1, -2) = planeTopPhysicalLine (1, 2) :=
    planeTopPhysicalLine_reflectY_of_horizontal (1, 2) (by decide)
  rw [topSexticSignTable_eq]
  norm_num [h₁, h₂, h₃] <;> ring

/-- The cosine multiplier of the horizontal part of the two-cross
table after pairing its reflected shifts. -/
theorem topPairedHorizontal_cosineMultiplier (x y : ℝ) :
    -1 + Real.cos (2 * x) - Real.cos (2 * y) +
        Real.cos (2 * x + 2 * y) / 2 + Real.cos (2 * x - 2 * y) / 2 =
      -4 * Real.sin x ^ 2 * Real.cos y ^ 2 := by
  calc
    _ = (Real.cos (2 * x) - 1) * (1 + Real.cos (2 * y)) := by
      rw [Real.cos_add, Real.cos_sub]
      ring
    _ = _ := by
      rw [Real.cos_two_mul, Real.cos_two_mul]
      linear_combination 4 * Real.cos y ^ 2 * Real.sin_sq_add_cos_sq x

end TiltedIsing.Impl.Reference.GMT17Native
