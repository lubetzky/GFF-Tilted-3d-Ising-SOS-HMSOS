-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Tactic

/-! # Cancellation of the free translation area in the pinned norm -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The mass of the Haar cell in the convention of the shell identity. -/
theorem referenceUV_squareTorus_haarArea (L : ℝ) [Fact (0 < L)] (hL : 0 < L) :
    (volume : Measure (ReferenceUVSquareTorus L)) Set.univ = ENNReal.ofReal (L^2) := by
  change ((volume : Measure (AddCircle L)).prod volume) Set.univ = _
  rw [← Set.univ_prod_univ, Measure.prod_prod, AddCircle.measure_univ,
    pow_two, ENNReal.ofReal_mul hL.le]

/-- Any diagram estimate carrying one free Haar translation becomes
a pinned estimate once the shell identity divides by the area. -/
theorem referenceUV_weightedVariation_pinned_le
    {Y : Type*} [MeasurableSpace Y]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (w : Y → ℝ≥0∞) (ν : VectorMeasure Y ℂ) (bound : ℝ≥0∞)
    (hb : (∫⁻ y, w y ∂ν.variation) ≤
      (volume : Measure (ReferenceUVSquareTorus L)) Set.univ * bound) :
    (∫⁻ y, w y ∂((((L : ℂ)^2)⁻¹ • ν).variation)) ≤ bound := by
  have hArea : 0 < L^2 := by positivity
  have hfin : ENNReal.ofReal (L^2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hne : ENNReal.ofReal (L^2) ≠ 0 := (ENNReal.ofReal_pos.mpr hArea).ne'
  rw [VectorMeasure.variation_smul, lintegral_smul_measure]
  change ‖(((L : ℂ)^2)⁻¹)‖ₑ * (∫⁻ y, w y ∂ν.variation) ≤ bound
  rw [referenceUV_squareTorus_haarArea L hL] at hb
  have hs : ‖(((L : ℂ)^2)⁻¹)‖ₑ = (ENNReal.ofReal (L^2))⁻¹ := by
    rw [← ofReal_norm, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
      ENNReal.ofReal_inv_of_pos hArea]
  rw [hs, ← show (ENNReal.ofReal (L^2))⁻¹ * (ENNReal.ofReal (L^2) * bound) = bound by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hne hfin, one_mul]]
  exact mul_le_mul' le_rfl hb

end TiltedIsing.Impl.RG
