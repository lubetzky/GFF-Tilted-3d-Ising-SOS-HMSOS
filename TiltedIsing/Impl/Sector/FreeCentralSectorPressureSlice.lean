-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorStatements

import TiltedIsing.Impl.Dimers.TorusPressureLogTruncation
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-! # One-dimensional sections of the free pressure -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Real
open scoped Topology

noncomputable section

/-- The angular mean of the log-norm of a linear symbol is the log of the
larger coefficient norm, including equality of the two norms. -/
theorem freeSector_linearSymbol_mean (a : ℂ) {b : ℝ} (hb : 0 < b) :
    (2 * Real.pi)⁻¹ *
      ∫ x in Set.Icc (-Real.pi) Real.pi,
        Real.log ‖a + (b : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖ =
      Real.log (max ‖a‖ b) := by
  let f (x : ℝ) := Real.log ‖a + (b : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖
  have hf : Function.Periodic f (2 * Real.pi) := by
    intro x
    change Real.log ‖a + (b : ℂ) * Complex.exp (((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I)‖ = _
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hI : (∫ x in Set.Icc (-Real.pi) Real.pi, f x) = ∫ x in (0 : ℝ)..2 * Real.pi, f x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have h := hf.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
    exact h
  change (2 * Real.pi)⁻¹ * (∫ x in Set.Icc (-Real.pi) Real.pi, f x) = _
  rw [hI]
  have hcircle : (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..2 * Real.pi, f x) =
      circleAverage (fun z => Real.log ‖z - (-a)‖) 0 b := by
    simp only [circleAverage_def, smul_eq_mul, circleMap_zero, sub_neg_eq_add, f]
    simp_rw [add_comm a]
  rw [hcircle, circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hb.ne',
    sub_neg_eq_add, zero_add, Real.posLog_eq_log_max_one (by positivity),
    ← Real.log_mul hb.ne' (ne_of_gt (one_pos.trans_le (le_max_left _ _))),
    mul_max_of_nonneg _ _ hb.le, mul_one, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul,
    max_comm]

private theorem freeSectorLogNorm_integrable (ρ : OpenDensitySimplex) :
    IntegrableOn (fun k => Real.log ‖freeDispersion (freeWeights ρ) k‖) momentumSquare
      ((volume : Measure ℝ).prod volume) := by
  let w := Transfer.densityLiquidWeights ρ
  have hfinite : IsFiniteMeasure ((volume.prod volume).restrict momentumSquare) := by
    unfold momentumSquare
    rw [← Measure.prod_restrict]
    infer_instance
  have hm : (fun k => Real.log ‖freeDispersion (freeWeights ρ) k‖) =ᵐ[
      (volume.prod volume).restrict momentumSquare]
        fun k => Real.log ‖kasteleynSymbol w k‖ - Real.log w.a := by
    filter_upwards [Dimers.kasteleynSymbol_ne_zero_ae_on_square w] with k hk
    rw [Transfer.densityLiquid_symbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos w.a_pos, Real.log_mul w.a_pos.ne', add_sub_cancel_left]
    apply norm_ne_zero_iff.mpr
    intro hz
    exact hk (by rw [Transfer.densityLiquid_symbol, hz, mul_zero])
  exact ((kasteleynLogNorm_integrableOn_momentumSquare w).sub (integrable_const _)).congr
    hm.symm

private theorem linearSymbol_slice (a : ℂ) {b : ℝ} (hb : 0 < b) :
    (∫ x in Set.Icc (-Real.pi) Real.pi,
        Real.log ‖a + (b : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖) =
      (2 * Real.pi) * Real.log (max ‖a‖ b) := by
  rw [← freeSector_linearSymbol_mean a hb, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_mul]

/-- Statement — the pressure of the proof of Lemma 5.41 [`lem:free-central-sector`],
with the second momentum integrated out. This identity holds for
every interior density in the source sine-ratio gauge. -/
theorem freeSectorPressure_eq_secondSlice (ρ : OpenDensitySimplex) :
    freeSectorPressure ρ = (2 * Real.pi)⁻¹ *
      ∫ x in Set.Icc (-Real.pi) Real.pi,
        Real.log (max ‖1 + (freeWeights ρ 1 : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖
          (freeWeights ρ 2)) := by
  let I := Set.Icc (-Real.pi) Real.pi
  let f (k : ℝ × ℝ) := Real.log ‖freeDispersion (freeWeights ρ) k‖
  have hf : Integrable f (((volume : Measure ℝ).restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact freeSectorLogNorm_integrable ρ
  have hs (x : ℝ) :
      (∫ y in I, f (x, y)) = (2 * Real.pi) *
        Real.log (max ‖1 + (freeWeights ρ 1 : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖
          (freeWeights ρ 2)) := by
    simpa only [I, f, freeDispersion] using
      linearSymbol_slice (1 + (freeWeights ρ 1 : ℂ) * Complex.exp ((x : ℂ) * Complex.I))
        (Transfer.freeWeights_positive ρ 2)
  change ((2 * Real.pi) ^ 2)⁻¹ * (∫ k in I ×ˢ I, f k ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict, integral_prod f hf]
  simp_rw [hs]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- The pressure formula with the first momentum integrated out. -/
theorem freeSectorPressure_eq_firstSlice (ρ : OpenDensitySimplex) :
    freeSectorPressure ρ = (2 * Real.pi)⁻¹ *
      ∫ y in Set.Icc (-Real.pi) Real.pi,
        Real.log (max ‖1 + (freeWeights ρ 2 : ℂ) * Complex.exp ((y : ℂ) * Complex.I)‖
          (freeWeights ρ 1)) := by
  let I := Set.Icc (-Real.pi) Real.pi
  let f (k : ℝ × ℝ) := Real.log ‖freeDispersion (freeWeights ρ) k‖
  have hf : Integrable f (((volume : Measure ℝ).restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact freeSectorLogNorm_integrable ρ
  have hs (y : ℝ) :
      (∫ x in I, f (x, y)) = (2 * Real.pi) *
        Real.log (max ‖1 + (freeWeights ρ 2 : ℂ) * Complex.exp ((y : ℂ) * Complex.I)‖
          (freeWeights ρ 1)) := by
    let c : ℂ := (freeWeights ρ 2 : ℂ) * Complex.exp ((y : ℂ) * Complex.I)
    calc
      _ = ∫ x in I, Real.log ‖1 + c + (freeWeights ρ 1 : ℂ) *
        Complex.exp ((x : ℂ) * Complex.I)‖ := by
          congr 1
          funext x
          change Real.log ‖1 + (freeWeights ρ 1 : ℂ) * Complex.exp ((x : ℂ) * Complex.I) + c‖ = _
          rw [add_right_comm]
      _ = _ := by
        simpa only [I] using linearSymbol_slice (1 + c) (Transfer.freeWeights_positive ρ 1)
  change ((2 * Real.pi) ^ 2)⁻¹ * (∫ k in I ×ˢ I, f k ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict, integral_prod_symm f hf]
  simp_rw [hs]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  field_simp [Real.pi_ne_zero]

end

end TiltedIsing.Impl.RG

end
