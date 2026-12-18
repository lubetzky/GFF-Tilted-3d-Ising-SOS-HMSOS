-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
public import Mathlib.Analysis.Fourier.AddCircleMulti
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopSexticIntegral
import TiltedIsing.Impl.RG.InfraredCovarianceTorusReconstruction
import Mathlib.Tactic

/-! # Fourier coefficients of the horizontal top-shell line

The normalized Haar coefficients on the unit momentum torus agree with
the plane covariance integral after the change of variables by (2\pi).
An odd-even character projection extracts the horizontal line.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open MeasureTheory UnitAddTorus TiltedIsing.Impl.RG

/-- The horizontal multiplier prior to projection and torus lifting. -/
@[expose] noncomputable def topHorizontalLift (p : ℝ × ℝ) : ℂ :=
  2 * (covarianceLift 0 0 0 p + covarianceLift 0 0 1 p)

private noncomputable def topHorizontalUnit (q : Fin 2 → ℝ) : ℂ :=
  topHorizontalLift ((2 * Real.pi) • (q 0, q 1))

private theorem topHorizontalUnit_zero (q : Fin 2 → ℝ)
    (hq : ∃ i, 1 / 2 ≤ |q i|) : topHorizontalUnit q = 0 := by
  obtain ⟨i, hi⟩ := hq
  have hpi : 0 < 2 * Real.pi := by positivity
  have haxis : 2 * Real.pi / 3 ≤ |((2 * Real.pi) • (q 0, q 1) : ℝ × ℝ).1| ∨
      2 * Real.pi / 3 ≤ |((2 * Real.pi) • (q 0, q 1) : ℝ × ℝ).2| := by
    have h := mul_le_mul_of_nonneg_left hi hpi.le
    rcases Fin.eq_zero_or_eq_succ i with hi₀ | ⟨i, hi₀⟩
    · subst hi₀
      left
      change 2 * Real.pi / 3 ≤ |(2 * Real.pi) * q 0|
      rw [abs_mul, abs_of_pos hpi]
      linarith [Real.pi_pos]
    · have hie : i = 0 := Subsingleton.elim _ _
      subst i
      subst hi₀
      change 2 * Real.pi * (1 / 2) ≤ 2 * Real.pi * |q 1| at h
      right
      change 2 * Real.pi / 3 ≤ |(2 * Real.pi) * q 1|
      rw [abs_mul, abs_of_pos hpi]
      linarith [Real.pi_pos]
  simp only [topHorizontalUnit, topHorizontalLift, covarianceLift_zero_of_axis _ _ _ haxis,
    add_zero, mul_zero]

private theorem topHorizontalUnit_continuous : Continuous topHorizontalUnit := by
  have h (γ : Fin 4) := (covarianceLift_contDiff 0 (by simp : ‖(0 : ℂ)‖ < 1) γ).continuous
  exact (continuous_const.mul ((h 0).add (h 1))).comp
    (show Continuous (fun q : Fin 2 → ℝ => (2 * Real.pi) • (q 0, q 1)) by fun_prop)

/-- The unprojected horizontal symbol on the normalized unit torus. -/
noncomputable def planeTopHorizontalSymbol : C(UnitAddTorus (Fin 2), ℂ) :=
  ⟨infraredCentralTorusLift topHorizontalUnit,
    infraredCentralTorusLift_continuous topHorizontalUnit_continuous topHorizontalUnit_zero⟩

private theorem topHorizontal_fourier_character (x : Fin 2 → ℤ) (q : Fin 2 → ℝ) :
    mFourier (-x) (fun i => (q i : UnitAddCircle)) =
      positionCharacter (-((2 * Real.pi) • (q 0, q 1))) (x 0, x 1) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, fourier_coe_apply,
    Pi.neg_apply, positionCharacter, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The unprojected symbol has the expected plane Fourier integral.
The Haar measure supplies the normalization (1/(2\pi)^2). -/
theorem planeTopHorizontalSymbol_coeff (x : Fin 2 → ℤ) :
    mFourierCoeff planeTopHorizontalSymbol x =
      ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ∫ p : ℝ × ℝ,
        positionCharacter (-p) (x 0, x 1) * topHorizontalLift p := by
  let F (p : ℝ × ℝ) := positionCharacter (-p) (x 0, x 1) * topHorizontalLift p
  change mFourierCoeff (infraredCentralTorusLift topHorizontalUnit) x = _
  rw [infraredCentralTorusLift_fourierCoeff _ topHorizontalUnit_zero]
  simp_rw [topHorizontal_fourier_character, smul_eq_mul]
  change (∫ q : Fin 2 → ℝ, F ((2 * Real.pi) • (q 0, q 1))) = _
  have hprod : (∫ q : Fin 2 → ℝ, F ((2 * Real.pi) • (q 0, q 1))) =
      ∫ q : ℝ × ℝ, F ((2 * Real.pi) • q) :=
    (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp
      MeasurableEquiv.finTwoArrow.measurableEmbedding (fun q : ℝ × ℝ => F ((2 * Real.pi) • q))
  rw [hprod]
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := by positivity), hdim]
  simp [F, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]

/-- On the horizontal parity class the unprojected coefficient is the
actual restored top-shell line. -/
theorem planeTopHorizontalSymbol_coeff_on_horizontal (x : Fin 2 → ℤ)
    (hx : x 0 % 2 = 1 ∧ x 1 % 2 = 0) :
    mFourierCoeff planeTopHorizontalSymbol x = planeTopPhysicalLine (x 0, x 1) := by
  rw [planeTopHorizontalSymbol_coeff, topHorizontalLine_eq_integral _ hx]
  simp only [topHorizontalLift, mul_left_comm (positionCharacter _ _) 2, integral_const_mul]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
