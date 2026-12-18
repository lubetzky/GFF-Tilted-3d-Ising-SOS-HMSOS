-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorFarGeometry

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # A centered reciprocal-cell stencil exact on quadratics -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped Classical

noncomputable section

private abbrev intervalMeasure : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)

private abbrev squareMeasure : Measure (ℝ × ℝ) := intervalMeasure.prod intervalMeasure

private theorem freeSector_squareMeasure_eq :
    squareMeasure = ((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare := by
  unfold squareMeasure intervalMeasure
  rw [Measure.prod_restrict]
  rfl

private theorem intervalMeasure_real_univ : intervalMeasure.real univ = 2 * Real.pi := by
  simp [Measure.real, Real.volume_Ioc, show Real.pi - -Real.pi = 2 * Real.pi by ring, Real.pi_pos.le]

private theorem squareMeasure_real_univ : squareMeasure.real univ = (2 * Real.pi) ^ 2 := by
  unfold squareMeasure Measure.real
  rw [← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  exact (congrArg₂ (· * ·) intervalMeasure_real_univ intervalMeasure_real_univ).trans (sq _).symm

local instance intervalMeasureFinite :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)) := by
  refine ⟨?_⟩
  simp [Real.volume_Ioc]

/-- Average on the principal offset square. -/
def freeSectorOffsetMean (f : ℝ × ℝ → ℝ) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * ∫ u in freeSectorPrincipalSquare, f u ∂((volume : Measure ℝ).prod volume)

theorem freeSectorOffsetMean_logSymbol (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (z : Circle × Circle) :
    freeSectorOffsetMean (freeSectorLogSymbol ρ ∘ freeSectorReciprocalCellPoint T z) =
      freeSectorCellLogMean T ρ z := rfl

/-- The cell average of a quadratic equals this weighted evaluation at
the center and the four full period offsets. The sample weights are
5/6 at the center and 1/24 at each neighboring grid point. -/
def freeSectorOffsetStencil (f : ℝ × ℝ → ℝ) : ℝ :=
  (5 / 6 : ℝ) * f 0 +
    (f (freeSectorPeriodStep true) + f (-freeSectorPeriodStep true) +
      f (freeSectorPeriodStep false) + f (-freeSectorPeriodStep false)) / 24

private def degreePairs : Fin 6 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]

private def monomial (i : Fin 6) (u : ℝ × ℝ) : ℝ :=
  u.1 ^ (degreePairs i).1 * u.2 ^ (degreePairs i).2

/-- Quadratic in the two offset coordinates with coefficients in the order
constant, first, second, first squared, mixed, second squared. -/
def freeSectorOffsetQuadratic (c : Fin 6 → ℝ) (u : ℝ × ℝ) : ℝ :=
  c 0 + c 1 * u.1 + c 2 * u.2 + c 3 * u.1 ^ 2 + c 4 * u.1 * u.2 + c 5 * u.2 ^ 2

private theorem freeSectorOffsetQuadratic_eq_sum (c : Fin 6 → ℝ) :
    freeSectorOffsetQuadratic c = fun u => ∑ i, c i * monomial i u := by
  funext u
  simp [freeSectorOffsetQuadratic, Fin.sum_univ_six, monomial, degreePairs]
  ring

private theorem intervalMeasure_integrable_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) intervalMeasure :=
  ((continuous_pow n).integrableOn_Icc).mono_set Ioc_subset_Icc_self

private theorem freeSector_integrable_monomial (i : Fin 6) :
    Integrable (monomial i) squareMeasure :=
  (intervalMeasure_integrable_pow _).mul_prod (intervalMeasure_integrable_pow _)

private theorem freeSector_integrable_quadratic (c : Fin 6 → ℝ) :
    Integrable (freeSectorOffsetQuadratic c) squareMeasure := by
  rw [freeSectorOffsetQuadratic_eq_sum]
  exact integrable_finsetSum _ fun i _ => (freeSector_integrable_monomial i).const_mul (c i)

private theorem intervalMeasure_integral_pow (n : ℕ) :
    ∫ x, x ^ n ∂intervalMeasure =
      (Real.pi ^ (n + 1) - (-Real.pi) ^ (n + 1)) / (n + 1 : ℕ) := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  simp

private theorem freeSectorOffsetMean_monomial (i : Fin 6) :
    freeSectorOffsetMean (monomial i) = freeSectorOffsetStencil (monomial i) := by
  rw [freeSectorOffsetMean, ← freeSector_squareMeasure_eq]
  change ((2 * Real.pi) ^ 2)⁻¹ * (∫ x, x.1 ^ (degreePairs i).1 *
    x.2 ^ (degreePairs i).2 ∂squareMeasure) = _
  rw [integral_prod_mul (μ := intervalMeasure) (ν := intervalMeasure)
    (fun x : ℝ => x ^ (degreePairs i).1) (fun x : ℝ => x ^ (degreePairs i).2),
    intervalMeasure_integral_pow,
    intervalMeasure_integral_pow]
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  fin_cases i <;> norm_num [freeSectorOffsetStencil, monomial, degreePairs, freeSectorPeriodStep,
    Fin.isValue, Prod.fst_neg, Prod.snd_neg] <;> field_simp <;> ring

private theorem freeSectorOffsetMean_quadratic (c : Fin 6 → ℝ) :
    freeSectorOffsetMean (freeSectorOffsetQuadratic c) =
      freeSectorOffsetStencil (freeSectorOffsetQuadratic c) := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
      Integrable (fun u => c i * monomial i u) squareMeasure :=
    fun i _ => (freeSector_integrable_monomial i).const_mul (c i)
  have hmean : freeSectorOffsetMean (freeSectorOffsetQuadratic c) =
      ∑ i, c i * freeSectorOffsetMean (monomial i) := by
    simp only [freeSectorOffsetMean, ← freeSector_squareMeasure_eq, freeSectorOffsetQuadratic_eq_sum,
      integral_finsetSum _ hint,
      integral_const_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hmean]
  simp only [freeSectorOffsetMean_monomial, freeSectorOffsetStencil, freeSectorOffsetQuadratic_eq_sum,
    div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A uniform pointwise quadratic remainder bounds the error of the
stencil by twice that remainder. The full offsets are explicitly covered
because they are farther out in the offset square's coordinate axes. -/
theorem freeSectorOffsetMean_sub_stencil_le (f : ℝ × ℝ → ℝ) (c : Fin 6 → ℝ)
    (hf : IntegrableOn f freeSectorPrincipalSquare ((volume : Measure ℝ).prod volume))
    {E : ℝ} (hE : 0 ≤ E)
    (hcell : ∀ u ∈ freeSectorPrincipalSquare, |f u - freeSectorOffsetQuadratic c u| ≤ E)
    (hzero : f 0 = freeSectorOffsetQuadratic c 0)
    (hpos : ∀ b, |f (freeSectorPeriodStep b) - freeSectorOffsetQuadratic c (freeSectorPeriodStep b)| ≤ E)
    (hneg : ∀ b, |f (-freeSectorPeriodStep b) - freeSectorOffsetQuadratic c (-freeSectorPeriodStep b)| ≤ E) :
    |freeSectorOffsetMean f - freeSectorOffsetStencil f| ≤ 2 * E := by
  let q := freeSectorOffsetQuadratic c
  have hm : |freeSectorOffsetMean f - freeSectorOffsetMean q| ≤ E := by
    rw [IntegrableOn, ← freeSector_squareMeasure_eq] at hf
    have hAE : ∀ᵐ u ∂squareMeasure, ‖f u - q u‖ ≤ E := by
      rw [freeSector_squareMeasure_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with u hu
      exact hcell u hu
    have hbound := norm_integral_le_of_norm_le_const hAE
    rw [squareMeasure_real_univ, Real.norm_eq_abs,
      integral_sub hf (freeSector_integrable_quadratic c)] at hbound
    rw [freeSectorOffsetMean, freeSectorOffsetMean, ← freeSector_squareMeasure_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹)]
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by
      field_simp [Real.pi_pos.ne'])
  have hs : |freeSectorOffsetStencil q - freeSectorOffsetStencil f| ≤ E := by
    have hp₁ := abs_le.mp (hpos true)
    have hp₂ := abs_le.mp (hpos false)
    have hn₁ := abs_le.mp (hneg true)
    have hn₂ := abs_le.mp (hneg false)
    unfold freeSectorOffsetStencil
    rw [show q 0 = f 0 from hzero.symm]
    apply abs_le.mpr
    constructor <;> linarith
  calc
    _ = |(freeSectorOffsetMean f - freeSectorOffsetMean q) +
          (freeSectorOffsetStencil q - freeSectorOffsetStencil f)| := by
      rw [show freeSectorOffsetMean q = freeSectorOffsetStencil q from freeSectorOffsetMean_quadratic c]
      congr 1
      ring
    _ ≤ |freeSectorOffsetMean f - freeSectorOffsetMean q| +
          |freeSectorOffsetStencil q - freeSectorOffsetStencil f| := abs_add_le _ _
    _ ≤ 2 * E := by linarith

end

end TiltedIsing.Impl.RG

end
