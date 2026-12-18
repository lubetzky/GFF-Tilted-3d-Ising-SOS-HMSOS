-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopCoefficientIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! # The original-field line on the top shell

Restoring the four Fermi characters in (2.22) pairs the two equal
copies of each massless Majorana chirality. The resulting original
line vanishes on even checkerboard displacements.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators
open MeasureTheory GMT17NativeShell TiltedIsing.Impl.RG

/-- The original-field covariance with the four phases restored. -/
noncomputable def planeTopPhysicalLine (x : Position) : ℂ :=
  ∑ γ : Fin 4, fermiPrefactor γ ^ 2 * fermiPhase γ x *
    planeCovariance 0 0 (x, γ) (0, γ)

private theorem exp_pi_integer (k : ℤ) :
    Complex.exp (((k : ℂ) * (Real.pi : ℂ)) * Complex.I) =
      if k % 2 = 0 then 1 else -1 := by
  rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite]
  simp only [Int.even_iff]

private theorem top_fermiPhase_zero (x : Position) : fermiPhase 0 x = 1 := by
  simp [fermiPhase, fermiPoint, positionCharacter]

private theorem top_fermiPhase_one (x : Position) :
    fermiPhase 1 x = if x.1 % 2 = 0 then 1 else -1 := by
  rw [← exp_pi_integer]
  simp only [fermiPhase, fermiPoint, positionCharacter, Matrix.cons_val_zero,
    Matrix.cons_val_succ, zero_mul, add_zero]
  push_cast
  ring_nf

private theorem top_fermiPhase_two (x : Position) :
    fermiPhase 2 x = if (x.1 + x.2) % 2 = 0 then 1 else -1 := by
  rw [← exp_pi_integer]
  simp only [fermiPhase, fermiPoint, positionCharacter, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  push_cast
  ring_nf

private theorem top_fermiPhase_three (x : Position) :
    fermiPhase 3 x = if x.2 % 2 = 0 then 1 else -1 := by
  rw [← exp_pi_integer]
  simp only [fermiPhase, fermiPoint, positionCharacter, Matrix.cons_val_zero,
    Matrix.cons_val_succ, zero_mul, zero_add]
  push_cast
  ring_nf

private theorem planeTopLine_two (x : Position) :
    planeCovariance 0 0 (x, 2) (0, 2) = planeCovariance 0 0 (x, 0) (0, 0) := by
  simp only [planeCovariance, ite_true, covarianceLift]
  rfl

private theorem planeTopLine_three (x : Position) :
    planeCovariance 0 0 (x, 3) (0, 3) = planeCovariance 0 0 (x, 1) (0, 1) := by
  simp only [planeCovariance, ite_true, covarianceLift]
  rfl

/-- On the odd-even sublattice the original line is twice the sum of
the two chiral lines. On the even-odd sublattice it is twice their
difference. Both other parity classes have zero covariance. -/
theorem planeTopPhysicalLine_eq_chiral_pair (x : Position) :
    let Gplus := planeCovariance 0 0 (x, 0) (0, 0)
    let Gminus := planeCovariance 0 0 (x, 1) (0, 1)
    planeTopPhysicalLine x =
      if x.1 % 2 = 1 ∧ x.2 % 2 = 0 then 2 * (Gplus + Gminus)
      else if x.1 % 2 = 0 ∧ x.2 % 2 = 1 then 2 * (Gplus - Gminus)
      else 0 := by
  let Gplus := planeCovariance 0 0 (x, 0) (0, 0)
  let Gminus := planeCovariance 0 0 (x, 1) (0, 1)
  have h :
      planeTopPhysicalLine x =
        Gplus - fermiPhase 1 x * Gminus - fermiPhase 2 x * Gplus + fermiPhase 3 x * Gminus := by
    unfold planeTopPhysicalLine
    rw [Fin.sum_univ_four, planeTopLine_two, planeTopLine_three, top_fermiPhase_zero]
    rw [show fermiPrefactor 0 = 1 from rfl, show fermiPrefactor 1 = -Complex.I from rfl,
      show fermiPrefactor 2 = Complex.I from rfl, show fermiPrefactor 3 = 1 from rfl]
    simp only [one_pow, one_mul]
    rw [show (-Complex.I) ^ 2 = -1 by simp [neg_sq, pow_two, Complex.I_mul_I],
      show Complex.I ^ 2 = -1 by simp [pow_two, Complex.I_mul_I]]
    dsimp only [Gplus, Gminus]
    ring
  dsimp only
  rw [h, top_fermiPhase_one, top_fermiPhase_two, top_fermiPhase_three]
  have h₁ : x.1 % 2 = 0 ∨ x.1 % 2 = 1 := by omega
  have h₂ : x.2 % 2 = 0 ∨ x.2 % 2 = 1 := by omega
  obtain h₁ | h₁ := h₁ <;> obtain h₂ | h₂ := h₂ <;>
    rw [Int.add_emod, h₁, h₂] <;> norm_num <;> dsimp only [Gplus, Gminus] <;> ring

private theorem topShellLift_neg (p : ℝ × ℝ) : shellLift 0 (-p) = shellLift 0 p := by
  unfold shellLift cutoffLift topLift GMT17NativeShell.cutoff momentumNorm
  simp [topFactor_even, neg_sq]

private theorem topShellLift_swap (p : ℝ × ℝ) : shellLift 0 p.swap = shellLift 0 p := by
  unfold shellLift cutoffLift topLift GMT17NativeShell.cutoff momentumNorm
  simp [mul_comm, add_comm]

private noncomputable def horizontalShellIntegrand (p : ℝ × ℝ) : ℂ :=
  positionCharacter (-p) e₁ * (covarianceLift 0 0 0 p + covarianceLift 0 0 1 p)

private theorem horizontalShellIntegrand_integrable : Integrable horizontalShellIntegrand := by
  have h₀ := planeCovariance_integrand_integrable 0 (by simp : ‖(0 : ℂ)‖ < 1) 0 e₁
  have h₁ := planeCovariance_integrand_integrable 0 (by simp : ‖(0 : ℂ)‖ < 1) 1 e₁
  have he : horizontalShellIntegrand = fun p =>
      positionCharacter (-p) e₁ * covarianceLift 0 0 0 p +
        positionCharacter (-p) e₁ * covarianceLift 0 0 1 p := by
    funext p
    rw [horizontalShellIntegrand, mul_add]
  rw [he]
  exact h₀.add h₁

private theorem horizontalShellIntegrand_eq (p : ℝ × ℝ) :
    horizontalShellIntegrand p =
      ((Real.cos p.1 : ℂ) - (Real.sin p.1 : ℂ) * Complex.I) *
        ((shellLift 0 p : ℂ) * Complex.I * (Real.sin p.1 : ℂ) /
          ((Real.sin p.1 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2)) := by
  have hphase : positionCharacter (-p) e₁ =
      (Real.cos p.1 : ℂ) - (Real.sin p.1 : ℂ) * Complex.I := by
    have he : positionCharacter (-p) e₁ = Complex.exp ((↑(-p.1) : ℂ) * Complex.I) := by
      simp only [positionCharacter, e₁, Prod.fst_neg, Prod.snd_neg, Int.cast_one, Int.cast_zero,
        mul_one, mul_zero, add_zero]
    rw [he, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      neg_mul, sub_eq_add_neg]
  have hsum : covarianceLift 0 0 0 p + covarianceLift 0 0 1 p =
      (shellLift 0 p : ℂ) * Complex.I * (Real.sin p.1 : ℂ) /
        ((Real.sin p.1 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2) := by
    let x : ℂ := (Real.sin p.1 : ℂ)
    let y : ℂ := (Real.sin p.2 : ℂ)
    let f : ℂ := (shellLift 0 p : ℂ)
    have hd₀ : dirac true (sineMomentum p) = -Complex.I * x + y := by
      apply Complex.ext <;> simp [-Complex.ofReal_sin, dirac, sineMomentum, x, y,
        Complex.mul_re, Complex.mul_im]
    have hd₁ : dirac false (sineMomentum p) = -Complex.I * x - y := by
      apply Complex.ext <;> simp [-Complex.ofReal_sin, dirac, sineMomentum, x, y,
        Complex.mul_re, Complex.mul_im]
    have hmul : (-Complex.I * x + y) * (-Complex.I * x - y) = -(x ^ 2 + y ^ 2) := by
      calc
        _ = Complex.I ^ 2 * x ^ 2 - y ^ 2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    simp only [covarianceLift, mul_zero, zero_mul, add_zero, mul_one, div_one]
    change f / (2 * dirac true (sineMomentum p)) +
      f / (2 * dirac false (sineMomentum p)) = f * Complex.I * x / (x ^ 2 + y ^ 2)
    rw [hd₀, hd₁]
    by_cases hxy : x ^ 2 + y ^ 2 = 0
    · have hr : Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 = 0 := by
        simpa only [x, y, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re,
          Complex.zero_re] using congrArg Complex.re hxy
      have hx : Real.sin p.1 = 0 := by nlinarith [sq_nonneg (Real.sin p.2)]
      have hy : Real.sin p.2 = 0 := by nlinarith [sq_nonneg (Real.sin p.1)]
      simp only [x, y, hx, hy, Complex.ofReal_zero, mul_zero, add_zero,
        sub_zero, div_zero, zero_add, zero_pow (by decide : 2 ≠ 0)]
    · have hn : (-Complex.I * x + y) * (-Complex.I * x - y) ≠ 0 :=
        hmul ▸ neg_ne_zero.mpr hxy
      rw [div_add_div f f (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hn))
        (mul_ne_zero (by norm_num) (right_ne_zero_of_mul hn))]
      rw [show 2 * (-Complex.I * x + y) * (2 * (-Complex.I * x - y)) =
        4 * ((-Complex.I * x + y) * (-Complex.I * x - y)) by ring, hmul]
      field_simp [hxy]
      ring
  rw [horizontalShellIntegrand, hphase, hsum]

private theorem horizontal_shell_reflection_sum (p : ℝ × ℝ) :
    horizontalShellIntegrand p + horizontalShellIntegrand (-p) +
      (horizontalShellIntegrand p.swap + horizontalShellIntegrand (-p.swap)) =
        2 * (shellLift 0 p : ℂ) := by
  simp only [horizontalShellIntegrand_eq, Prod.fst_neg, Prod.snd_neg, Prod.fst_swap,
    Prod.snd_swap, Real.sin_neg, Real.cos_neg, topShellLift_neg, topShellLift_swap,
    Complex.ofReal_neg, neg_sq]
  let x : ℂ := (Real.sin p.1 : ℂ)
  let y : ℂ := (Real.sin p.2 : ℂ)
  have hcomm : y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 := add_comm ..
  change ((Real.cos p.1 : ℂ) - x * Complex.I) *
      ((shellLift 0 p : ℂ) * Complex.I * x / (x ^ 2 + y ^ 2)) +
    ((Real.cos p.1 : ℂ) - (-x) * Complex.I) *
      ((shellLift 0 p : ℂ) * Complex.I * (-x) / (x ^ 2 + y ^ 2)) +
    (((Real.cos p.2 : ℂ) - y * Complex.I) *
      ((shellLift 0 p : ℂ) * Complex.I * y / (y ^ 2 + x ^ 2)) +
    ((Real.cos p.2 : ℂ) - (-y) * Complex.I) *
      ((shellLift 0 p : ℂ) * Complex.I * (-y) / (y ^ 2 + x ^ 2))) =
    2 * (shellLift 0 p : ℂ)
  simp only [hcomm]
  by_cases hxy : x ^ 2 + y ^ 2 = 0
  · have hr : Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 = 0 := by
      simpa only [x, y, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re,
        Complex.zero_re] using congrArg Complex.re hxy
    have hx : Real.sin p.1 = 0 := by nlinarith [sq_nonneg (Real.sin p.2)]
    have hy : Real.sin p.2 = 0 := by nlinarith [sq_nonneg (Real.sin p.1)]
    simp [topShellLift_zero_of_sine_zero p ⟨hx, hy⟩]
  · field_simp [hxy]
    linear_combination
      ((shellLift 0 p : ℂ) * (-2) * (x ^ 2 + y ^ 2)) *
        (Complex.I_sq : Complex.I ^ 2 = -1)

/-- The original-field line on the positively ordered horizontal
displacement is the normalized top-shell mass. Its contribution in
the one-plaquette kinetic diagram therefore has a fixed sign. -/
theorem planeTopPhysicalLine_e₁ :
    planeTopPhysicalLine e₁ =
      ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, (shellLift 0 p : ℂ) := by
  let F := horizontalShellIntegrand
  have hF : Integrable F := horizontalShellIntegrand_integrable
  have hsum :
      (∫ p : ℝ × ℝ, (2 : ℂ) * (shellLift 0 p : ℂ)) =
        (∫ p, F p) + (∫ p, F (-p)) +
          ((∫ p : ℝ × ℝ, F p.swap) + (∫ p : ℝ × ℝ, F (-p.swap))) := by
    simp_rw [← horizontal_shell_reflection_sum]
    exact ((integral_add (hF.add hF.comp_neg) (hF.swap.add hF.comp_neg.swap)).trans
      (congrArg₂ (· + ·) (integral_add hF hF.comp_neg)
        (integral_add hF.swap hF.comp_neg.swap)))
  have hswap (g : ℝ × ℝ → ℂ) : (∫ p : ℝ × ℝ, g p.swap) = ∫ p, g p := by
    exact integral_prod_swap (μ := (volume : Measure ℝ)) (ν := volume) g
  rw [integral_const_mul, integral_neg_eq_self, hswap F,
    hswap (fun p => F (-p)), integral_neg_eq_self] at hsum
  have hmass : 2 * (∫ p, F p) = ∫ p : ℝ × ℝ, (shellLift 0 p : ℂ) := by
    linear_combination (-1 / 2 : ℂ) * hsum
  rw [planeTopPhysicalLine_eq_chiral_pair]
  have hp : e₁.1 % 2 = 1 ∧ e₁.2 % 2 = 0 := by decide
  rw [if_pos hp]
  simp only [planeCovariance, ite_true, Prod.mk_sub_mk, sub_zero]
  rw [← mul_add, ← integral_add
    (planeCovariance_integrand_integrable 0 (by simp : ‖(0 : ℂ)‖ < 1) 0 e₁)
    (planeCovariance_integrand_integrable 0 (by simp : ‖(0 : ℂ)‖ < 1) 1 e₁)]
  simp_rw [← mul_add]
  change 2 * (((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ∫ p, F p) = _
  rw [mul_left_comm, hmass]

end TiltedIsing.Impl.Reference.GMT17Native
