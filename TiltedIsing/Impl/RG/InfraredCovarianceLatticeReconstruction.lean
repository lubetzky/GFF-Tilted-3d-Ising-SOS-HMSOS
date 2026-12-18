-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceTorusReconstruction
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # The unphased shell lattice sum is zero (the proof of Lemma 5.18 [`lem:infrared-covariance`]) -/

public section
open MeasureTheory Set
open scoped FourierTransform
namespace TiltedIsing.Impl.RG

/-- Rescaling a physical momentum chart to the unit torus. -/
@[expose] noncomputable def infraredUnitChart (f : ℝ × ℝ → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  f (2 * Real.pi * x 0, 2 * Real.pi * x 1)

/-- The chart Fourier coefficient has the exact source Fourier normalization. -/
theorem infraredUnitChart_fourierCoeff (f : ℝ × ℝ → ℂ)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (infraredCentralTorusLift (infraredUnitChart f)) n =
      shellInverseFourierInterpolation f (-(n 0 : ℝ), -(n 1 : ℝ)) := by
  rw [infraredCentralTorusLift_fourierCoeff _ hz]
  let F : ℝ × ℝ → ℂ := fun q =>
    f q * Complex.exp (Complex.I * (momentumPairing q (-(n 0 : ℝ), -(n 1 : ℝ)) : ℂ))
  have heq (x : Fin 2 → ℝ) :
      UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • infraredUnitChart f x =
        F ((2 * Real.pi) • (x 0, x 1)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
      Pi.neg_apply, fourier_coe_apply, Int.cast_neg, Complex.ofReal_one, div_one, smul_eq_mul,
      infraredUnitChart, F, momentumPairing,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_intCast, Prod.smul_mk]
    rw [← Complex.exp_add]
    have hexp :
        2 * (Real.pi : ℂ) * Complex.I * -(n 0 : ℂ) * (x 0 : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * -(n 1 : ℂ) * (x 1 : ℂ) =
        Complex.I * ((2 * (Real.pi : ℂ) * (x 0 : ℂ)) * -(n 0 : ℂ) +
          (2 * (Real.pi : ℂ) * (x 1 : ℂ)) * -(n 1 : ℂ)) := by ring
    rw [hexp]
    ring
  simp_rw [heq]
  have he := (volume_preserving_finTwoArrow ℝ).integral_comp'
    (fun q : ℝ × ℝ => F ((2 * Real.pi) • q))
  change (∫ x : Fin 2 → ℝ, F ((2 * Real.pi) • (x 0, x 1))) = _ at he
  rw [he, Measure.integral_comp_smul]
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (by positivity : 0 < 2 * Real.pi)))]
  rfl

/-- The shell's chart has support strictly inside the fundamental square. -/
theorem shellMultiplier_unitChart_boundary_zero (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) (x : Fin 2 → ℝ)
    (hx : ∃ i, 1 / 2 ≤ |x i|) : infraredUnitChart (shellMultiplier D j flavor) x = 0 := by
  obtain ⟨i, hi⟩ := hx
  let q : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
  have hcomp : |2 * Real.pi * x i| ≤ momentumNorm q := by
    have hprod : ‖q‖ ≤ momentumNorm q := momentumProductNorm_le q
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · exact (le_max_left |q.1| |q.2|).trans hprod
    · exact (le_max_right |q.1| |q.2|).trans hprod
  have hlo : Real.pi ≤ momentumNorm q := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hcomp
    nlinarith [Real.pi_pos]
  apply shellMultiplier_eq_zero_of_not_mem_annulus D j flavor q
  intro hmem
  have hhi := hmem.2
  have hs := infraredScale_le_dStar D j
  have hchart := D.chart_radius
  linarith [D.dStar.property]

/-- Absolute summability of the actual nonlinear lattice covariance. -/
theorem shellCovariance_summable (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) :
    Summable (shellCovariance D j flavor) := by
  obtain ⟨C, c, hC, hc, hw⟩ := shellCovariance_uniform_weightedL1_zero D
  apply Summable.of_norm
  apply (hw j flavor).1.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  have he : 1 ≤ Real.exp ((c / 2) * Real.sqrt
      (infraredScale D j * momentumNorm (x.1, x.2))) := Real.one_le_exp (by positivity)
  exact le_mul_of_one_le_left (norm_nonneg _) he

/-- The unphased source shell covariance has zero lattice sum, by
absolutely convergent torus Fourier reconstruction and `f_j(0)=0`. -/
theorem shellCovariance_tsum_eq_zero (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) :
    ∑' x : ℤ × ℤ, shellCovariance D j flavor x = 0 := by
  let f := infraredUnitChart (shellMultiplier D j flavor)
  have hf : Continuous f := (shellMultiplier_contDiff D j flavor).continuous.comp
    (by fun_prop)
  have hz : ∀ x, (∃ i, 1 / 2 ≤ |x i|) → f x = 0 :=
    shellMultiplier_unitChart_boundary_zero D j flavor
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    (finTwoArrowEquiv ℤ).trans (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ))
  have heq (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) n =
        shellCovariance D j flavor (e n) := by
    rw [infraredUnitChart_fourierCoeff _ hz]
    have h := shellCovarianceInterpolation_at_lattice D j flavor (e n)
    convert h using 1; simp [shellCovarianceInterpolation, e, finTwoArrowEquiv]
  have hs : Summable (UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f)) := by
    have hh : UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) =
        fun n => shellCovariance D j flavor (e n) := funext heq
    rw [hh]
    exact (e.summable_iff).2 (shellCovariance_summable D j flavor)
  have h := infraredCentralTorusLift_tsum hf hz hs
  simp_rw [heq] at h
  rw [e.tsum_eq] at h
  have hzero : f 0 = 0 := by
    change shellMultiplier D j flavor (2 * Real.pi * (0 : ℝ), 2 * Real.pi * (0 : ℝ)) = 0
    simp only [mul_zero]
    by_cases hd : localDispersion D flavor (0, 0) = 0
    · simp [shellMultiplier, hd]
    · have hcut : infraredShellCutoff D j (0, 0) = 0 := by
        simp [infraredShellCutoff, D.chi_one (0, 0) (by simp [momentumNorm])]
      simp [shellMultiplier, hd, hcut]
  exact h.trans hzero

end TiltedIsing.Impl.RG
