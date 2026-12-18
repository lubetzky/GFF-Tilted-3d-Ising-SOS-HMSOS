-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSexticIntegral
import TiltedIsing.Impl.Reference.GMT17NativePlaneSampling
import Mathlib.Tactic

/-! # Coordinate exchange of the original top-shell line

The finite conjugation and coordinate-exchange formulas pass to the
plane at fixed displacements. The physical odd-even line is real,
and its even-odd counterpart acquires the factor `-I`.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter MeasureTheory

private theorem planeTopLine_reflectY_star (x : Position) (γ : Fin 4) :
    planeCovariance 0 0 (reflectY x, γ) (0, γ) =
      star (planeCovariance 0 0 (x, γ) (0, γ)) := by
  have hz : ‖(0 : ℂ)‖ < 1 := by simp
  have he := continuous_star.continuousAt.tendsto.comp
    (finiteCovariance_tendsto_plane 0 hz (x, γ) (0, γ))
  refine tendsto_nhds_unique (finiteCovariance_tendsto_plane 0 hz _ _)
    (he.congr fun n => ?_)
  simpa only [star_zero, Function.comp_apply, show reflectY (0 : Position) = 0 by simp [reflectY]] using
    (finiteCovariance_reflectY_star n 0 0 (x, γ) (0, γ)).symm

private theorem planeTopLine_diagonal_star (x : Position) (γ : Fin 4) :
    diagonalPairFactor γ *
      planeCovariance 0 0 (x.swap, interchangeDiagonal γ) (0, interchangeDiagonal γ) =
      star (planeCovariance 0 0 (x, γ) (0, γ)) := by
  have hz : ‖(0 : ℂ)‖ < 1 := by simp
  have he := continuous_star.continuousAt.tendsto.comp
    (finiteCovariance_tendsto_plane 0 hz (x, γ) (0, γ))
  refine tendsto_nhds_unique
    ((finiteCovariance_tendsto_plane 0 hz (x.swap, interchangeDiagonal γ)
      (0, interchangeDiagonal γ)).const_mul (diagonalPairFactor γ)) (he.congr fun n => ?_)
  simpa only [star_zero, Function.comp_apply, show (0 : Position).swap = 0 from rfl] using
    (finiteCovariance_diagonal_star n 0 0 (x, γ) (0, γ)).symm

/-- The original-field line is real on the odd-even displacements. -/
theorem planeTopPhysicalLine_star_of_horizontal (x : Position)
    (hx : x.1 % 2 = 1 ∧ x.2 % 2 = 0) :
    star (planeTopPhysicalLine x) = planeTopPhysicalLine x := by
  have hr : (reflectY x).1 % 2 = 1 ∧ (reflectY x).2 % 2 = 0 := by
    change x.1 % 2 = 1 ∧ (-x.2) % 2 = 0
    omega
  have h₀ := planeTopLine_reflectY_star x 0
  have h₁ := planeTopLine_reflectY_star x 1
  calc
    _ = planeTopPhysicalLine (reflectY x) := by
      simp only [planeTopPhysicalLine_eq_chiral_pair, ite_eq_left hx, ite_eq_left hr,
        star_mul, star_ofNat, star_add, h₀, h₁]
      exact mul_comm _ _
    _ = _ := planeTopPhysicalLine_reflectY_of_horizontal x hx

/-- Coordinate exchange takes an odd-even line to its even-odd
counterpart, with the original-field factor `-I`. -/
theorem planeTopPhysicalLine_swap_of_horizontal (x : Position)
    (hx : x.1 % 2 = 1 ∧ x.2 % 2 = 0) :
    planeTopPhysicalLine x.swap = -Complex.I * planeTopPhysicalLine x := by
  have hV : x.swap.1 % 2 = 0 ∧ x.swap.2 % 2 = 1 := ⟨hx.2, hx.1⟩
  have hno : ¬ (x.swap.1 % 2 = 1 ∧ x.swap.2 % 2 = 0) := by
    intro h
    have := hV.1
    have := h.1
    omega
  have he₀ : Complex.I * planeCovariance 0 0 (x.swap, 0) (0, 0) =
      star (planeCovariance 0 0 (x, 0) (0, 0)) := by
    simpa only [show interchangeDiagonal 0 = 0 by decide,
      show diagonalPairFactor 0 = Complex.I by simp [diagonalPairFactor, plusChirality]] using
      planeTopLine_diagonal_star x 0
  have hthree : planeCovariance 0 0 (x.swap, 3) (0, 3) =
      planeCovariance 0 0 (x.swap, 1) (0, 1) := by
    simp only [planeCovariance, ite_true, covarianceLift]
    rfl
  have he₁ : (-Complex.I) * planeCovariance 0 0 (x.swap, 1) (0, 1) =
      star (planeCovariance 0 0 (x, 1) (0, 1)) := by
    simpa only [show interchangeDiagonal 1 = 3 by decide,
      show diagonalPairFactor 1 = -Complex.I by simp [diagonalPairFactor, plusChirality], hthree] using
      planeTopLine_diagonal_star x 1
  have hr := planeTopPhysicalLine_star_of_horizontal x hx
  have hstar : Complex.I * planeTopPhysicalLine x.swap = star (planeTopPhysicalLine x) := by
    simp only [planeTopPhysicalLine_eq_chiral_pair, ite_eq_right hno, ite_eq_left hV,
      ite_eq_left hx, star_mul, star_ofNat, star_add]
    rw [← he₀, ← he₁]
    ring
  rw [hr] at hstar
  calc
    _ = (-Complex.I * Complex.I) * planeTopPhysicalLine x.swap := by
      rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    _ = _ := by rw [mul_assoc, hstar]

/-- The two sextic table orientations give equal contributions. The
exchanged external color sign multiplies the three vertical bond phases
in the second table. -/
theorem topSexticSignTable_rotated_eq_horizontal :
    (-(Complex.I ^ 3)) * (topSexticSignTable.map (fun dc =>
      (dc.2 : ℂ) * planeTopPhysicalLine dc.1.swap)).sum =
    (topSexticSignTable.map (fun dc => (dc.2 : ℂ) * planeTopPhysicalLine dc.1)).sum := by
  have h₁ := planeTopPhysicalLine_swap_of_horizontal (-1, 0) (by decide)
  have h₂ := planeTopPhysicalLine_swap_of_horizontal (-1, -2) (by decide)
  have h₃ := planeTopPhysicalLine_swap_of_horizontal (1, -2) (by decide)
  rw [topSexticSignTable_eq]
  norm_num only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_neg,
    Int.cast_ofNat, Int.cast_zero, zero_mul, zero_add, add_zero, h₁, h₂, h₃]
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, neg_neg]
  linear_combination (-32 * planeTopPhysicalLine (-1, 0) +
    16 * planeTopPhysicalLine (-1, -2) - 16 * planeTopPhysicalLine (1, -2)) * Complex.I_sq

/-- Summing both orientations of the sextic table gives minus a
quarter of the normalized mixed sine integral. -/
theorem topSexticSignTable_total_integral :
    (1 / 32 ^ 2 : ℂ) *
      ((topSexticSignTable.map (fun dc => (dc.2 : ℂ) * planeTopPhysicalLine dc.1)).sum +
        (-(Complex.I ^ 3)) * (topSexticSignTable.map (fun dc =>
          (dc.2 : ℂ) * planeTopPhysicalLine dc.1.swap)).sum) =
      (-1 / 4 : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ∫ p : ℝ × ℝ,
        (shellLift 0 p : ℂ) * ((Real.sin p.1 : ℂ) ^ 2 * (Real.sin p.2 : ℂ) ^ 2) /
          ((Real.sin p.1 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2) := by
  rw [topSexticSignTable_rotated_eq_horizontal, ← two_mul, mul_left_comm,
    topSexticSignTable_horizontal_integral]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
