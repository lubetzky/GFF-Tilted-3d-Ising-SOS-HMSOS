-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTableEvaluation
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
import Mathlib.Tactic

/-! # The signed horizontal sextic table as a plane integral

Reflect the second coordinate to form the cosine of the displaced
line. Central inversion then leaves the real horizontal sine square.
The final cosine difference supplies the vertical sine square.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open MeasureTheory

private theorem topHorizontalLine_eq_integral (x : Position) (hx : x.1 % 2 = 1 ∧ x.2 % 2 = 0) :
    planeTopPhysicalLine x =
      2 * ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ∫ p : ℝ × ℝ,
        positionCharacter (-p) x * (covarianceLift 0 0 0 p + covarianceLift 0 0 1 p) := by
  rw [planeTopPhysicalLine_eq_chiral_pair, if_pos hx]
  simp only [planeCovariance, ite_true, Prod.mk_sub_mk, sub_zero]
  rw [← mul_add, ← integral_add
    (planeCovariance_integrand_integrable 0 (by simp : ‖(0 : ℂ)‖ < 1) 0 x)
    (planeCovariance_integrand_integrable 0 (by simp : ‖(0 : ℂ)‖ < 1) 1 x)]
  simp only [← mul_add, mul_assoc]

private theorem topCharacter_one_y (p : ℝ × ℝ) (y : ℤ) :
    positionCharacter (-p) (1, y) = positionCharacter (-p) e₁ *
      Complex.exp (((-(p.2 * (y : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  simp only [positionCharacter, Prod.fst_neg, Prod.snd_neg, e₁, Int.cast_one, Int.cast_zero,
    mul_one, mul_zero, add_zero, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem topCharacter_pair_average (p : ℝ × ℝ) :
    positionCharacter (-p) (1, 2) + positionCharacter (-p) (1, -2) =
      2 * (Real.cos (2 * p.2) : ℂ) * positionCharacter (-p) e₁ := by
  rw [topCharacter_one_y, topCharacter_one_y]
  rw [← mul_add]
  simp only [Int.cast_ofNat, Int.cast_neg, mul_neg, neg_neg, mul_comm p.2 (2 : ℝ)]
  rw [← neg_mul, neg_mul, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private theorem topSexticHorizontal_reflection (p : ℝ × ℝ) :
    horizontalShellIntegrand p * ((Real.cos (2 * p.2) : ℂ) - 1) +
      horizontalShellIntegrand (-p) * ((Real.cos (2 * (-p).2) : ℂ) - 1) =
      -4 * ((shellLift 0 p : ℂ) * ((Real.sin p.1 : ℂ) ^ 2 * (Real.sin p.2 : ℂ) ^ 2) /
        ((Real.sin p.1 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2)) := by
  simp only [horizontalShellIntegrand_eq, Prod.fst_neg, Prod.snd_neg, Real.sin_neg,
    Real.cos_neg, mul_neg, topShellLift_neg, Complex.ofReal_neg, neg_sq]
  have hcos : (Real.cos (2 * p.2) : ℂ) - 1 = -2 * (Real.sin p.2 : ℂ) ^ 2 := by
    rw [Real.cos_two_mul_eq_one_sub]
    push_cast
    ring
  rw [hcos, ← add_mul]
  simp only [← mul_div_assoc, ← add_div, div_mul_eq_mul_div₀]
  congr 1
  linear_combination 4 * (shellLift 0 p : ℂ) * (Real.sin p.1 : ℂ) ^ 2 *
    (Real.sin p.2 : ℂ) ^ 2 * Complex.I_sq

/-- The horizontal sextic table, with its (1/32^2) input factor,
evaluates to minus one eighth of the normalized mixed sine integral. -/
theorem topSexticSignTable_horizontal_integral :
    (1 / 32 ^ 2 : ℂ) * (topSexticSignTable.map (fun dc =>
      (dc.2 : ℂ) * planeTopPhysicalLine dc.1)).sum =
      (-1 / 8 : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ∫ p : ℝ × ℝ,
        (shellLift 0 p : ℂ) * ((Real.sin p.1 : ℂ) ^ 2 * (Real.sin p.2 : ℂ) ^ 2) /
          ((Real.sin p.1 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2) := by
  let F (p : ℝ × ℝ) := horizontalShellIntegrand p * ((Real.cos (2 * p.2) : ℂ) - 1)
  let N := ((2 * (Real.pi : ℂ)) ^ 2)⁻¹
  let c (p : ℝ × ℝ) := covarianceLift 0 0 0 p + covarianceLift 0 0 1 p
  have hi (x : Position) : Integrable (fun p => positionCharacter (-p) x * c p) := by
    simp only [c, mul_add]
    exact (planeCovariance_integrand_integrable 0 (by simp : ‖(0 : ℂ)‖ < 1) 0 x).add
      (planeCovariance_integrand_integrable 0 (by simp : ‖(0 : ℂ)‖ < 1) 1 x)
  have hF (p : ℝ × ℝ) : F p =
      (1 / 2 : ℂ) * (positionCharacter (-p) (1, 2) * c p +
        positionCharacter (-p) (1, -2) * c p) - positionCharacter (-p) e₁ * c p := by
    rw [← add_mul, topCharacter_pair_average]
    dsimp only [F, horizontalShellIntegrand, c]
    ring
  have hFm := (((hi (1, 2)).add (hi (1, -2))).const_mul (1 / 2 : ℂ)).sub (hi e₁)
  have hFe : F = fun p => (1 / 2 : ℂ) *
      ((fun p => positionCharacter (-p) (1, 2) * c p) +
        (fun p => positionCharacter (-p) (1, -2) * c p)) p -
      positionCharacter (-p) e₁ * c p := funext hF
  have hFi : Integrable F := hFe.symm ▸ hFm
  have h₁ : planeTopPhysicalLine (1, 2) - planeTopPhysicalLine (1, 0) =
      2 * N * ∫ p, F p := by
    rw [hFe, integral_sub (((hi (1, 2)).add (hi (1, -2))).const_mul (1 / 2)) (hi e₁),
      integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (hi (1, 2)) (hi (1, -2))]
    have hy : planeTopPhysicalLine (1, -2) = planeTopPhysicalLine (1, 2) :=
      planeTopPhysicalLine_reflectY_of_horizontal (1, 2) (by decide)
    have h12 := topHorizontalLine_eq_integral (1, 2) (by decide)
    have h1m2 := topHorizontalLine_eq_integral (1, -2) (by decide)
    have h10 := topHorizontalLine_eq_integral e₁ (by decide)
    change planeTopPhysicalLine (1, 2) = 2 * N * ∫ p, positionCharacter (-p) (1, 2) * c p at h12
    change planeTopPhysicalLine (1, -2) = 2 * N * ∫ p, positionCharacter (-p) (1, -2) * c p at h1m2
    change planeTopPhysicalLine (1, 0) = 2 * N * ∫ p, positionCharacter (-p) e₁ * c p at h10
    linear_combination (h12 + h1m2 - hy) / 2 - h10
  have h₂ : (∫ p, F p) = -2 * ∫ p : ℝ × ℝ,
      (shellLift 0 p : ℂ) * ((Real.sin p.1 : ℂ) ^ 2 * (Real.sin p.2 : ℂ) ^ 2) /
        ((Real.sin p.1 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2) := by
    have he := integral_add hFi hFi.comp_neg
    simp_rw [F, topSexticHorizontal_reflection] at he
    rw [integral_const_mul] at he
    change _ = (∫ p, F p) + (∫ p, F (-p)) at he
    rw [integral_neg_eq_self F] at he
    linear_combination -he / 2
  rw [topSexticSignTable_horizontal_sum, h₁, h₂]
  dsimp only [N]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
