-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-! # Variation convergence for the first-moment tests of occupied rows -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

/-- A bound on second moments upgrades total variation convergence to
convergence with a single position moment. The cutoff of the weight is
chosen before taking the limit in the period. -/
theorem packet7C3_weightedVariation_tendsto_of_secondMoment
    {J X : Type*} [MeasurableSpace X] {l : Filter J}
    (ν : J → Measure X) (w : X → ℝ) (hw : Measurable w) (hnonneg : ∀ x, 0 ≤ w x)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hν : Tendsto (fun j => ν j univ) l (𝓝 0))
    (hMoment : ∀ᶠ j in l, (∫⁻ x, ENNReal.ofReal (w x)^2 ∂ν j) ≤ C) :
    Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (w x) ∂ν j) l (𝓝 0) := by
  have hw' : Measurable (fun x => ENNReal.ofReal (w x)) := ENNReal.measurable_ofReal.comp hw
  have hTail : Tendsto (fun R : ℝ => ENNReal.ofReal R⁻¹ * C) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0))
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const h (Or.inr hC)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hHalf : 0 < ε/2 := ENNReal.half_pos (ne_of_gt hε)
  obtain ⟨R, hR, hSmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((ENNReal.tendsto_nhds_zero.mp hTail) (ε/2) hHalf)).exists
  have hMass : Tendsto (fun j => ENNReal.ofReal R * ν j univ) l (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal R) hν (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hMoment, (ENNReal.tendsto_nhds_zero.mp hMass) (ε/2) hHalf] with j hj hMassj
  have hPoint (x : X) : ENNReal.ofReal (w x) ≤
      ENNReal.ofReal R + ENNReal.ofReal R⁻¹ * ENNReal.ofReal (w x)^2 := by
    rw [← ENNReal.ofReal_pow (hnonneg x), ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le),
      ← ENNReal.ofReal_add hR.le (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : w x ≤ R
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    · have hRW : R ≤ w x := le_of_lt (not_le.mp h)
      have hSq : w x * R ≤ w x^2 := by nlinarith [mul_le_mul_of_nonneg_left hRW (hnonneg x)]
      have hPart := (le_div_iff₀ hR).mpr hSq
      rw [div_eq_mul_inv, mul_comm] at hPart
      exact hPart.trans (le_add_of_nonneg_left hR.le)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal R + ENNReal.ofReal R⁻¹ * ENNReal.ofReal (w x)^2 ∂ν j :=
      lintegral_mono hPoint
    _ = ENNReal.ofReal R * ν j univ +
        ENNReal.ofReal R⁻¹ * (∫⁻ x, ENNReal.ofReal (w x)^2 ∂ν j) := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (hw'.pow_const 2)]
    _ ≤ ENNReal.ofReal R * ν j univ + ENNReal.ofReal R⁻¹ * C :=
      add_le_add le_rfl (mul_le_mul' le_rfl hj)
    _ ≤ ε := (add_le_add hMassj hSmall).trans_eq (ENNReal.add_halves ε)

/-- A signed row with an integrable first-moment envelope can be tested
against a varying coefficient product once its weighted variation error
vanishes. The integrals use the actual complex coefficient measures. -/
theorem packet7C3_occupiedPairing_tendsto_of_weightedVariation
    {J X : Type*} [MeasurableSpace X] {l : Filter J} [l.IsCountablyGenerated]
    (ν : J → VectorMeasure X ℂ) (μ : VectorMeasure X ℂ)
    (F : J → X → ℂ) (G : X → ℂ) (w : X → ℝ)
    (hW : Integrable w μ.variation)
    (hWν : ∀ᶠ j in l, Integrable w (ν j).variation)
    (hF : ∀ᶠ j in l, Measurable (F j))
    (hBound : ∀ᶠ j in l, ∀ x, ‖F j x‖ ≤ w x)
    (hLimit : ∀ x, Tendsto (fun j => F j x) l (𝓝 (G x)))
    (hν : Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (w x) ∂(ν j - μ).variation) l (𝓝 0)) :
    let mul := ContinuousLinearMap.mul ℝ ℂ
    Tendsto (fun j => ∫ᵛ x, F j x ∂[mul; ν j]) l (𝓝 (∫ᵛ x, G x ∂[mul; μ])) := by
  intro mul
  have hTerm : Tendsto (fun j => ∫ᵛ x, F j x ∂[mul; μ]) l
      (𝓝 (∫ᵛ x, G x ∂[mul; μ])) :=
    VectorMeasure.tendsto_integral_filter_of_dominated_convergence w
      (hF.mono fun _ hj => hj.aestronglyMeasurable)
      (hBound.mono fun _ hj => ae_of_all _ hj) hW (ae_of_all _ hLimit)
  have hError : Tendsto (fun j => (∫ᵛ x, F j x ∂[mul; ν j]) -
      ∫ᵛ x, F j x ∂[mul; μ]) l (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hν
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hF, hBound, hWν] with j hm hb hj
    have hM : ‖mul‖ₑ ≤ 1 := by
      simpa only [← ofReal_norm, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    rw [← VectorMeasure.integral_sub_vectorMeasure
      (hj.mono' hm.aestronglyMeasurable (ae_of_all _ hb))
      (hW.mono' hm.aestronglyMeasurable (ae_of_all _ hb))]
    calc
      _ ≤ ‖mul‖ₑ * ∫⁻ x, ‖F j x‖ₑ ∂(ν j - μ).variation :=
        VectorMeasure.enorm_integral_le_lintegral_enorm
      _ ≤ ∫⁻ x, ‖F j x‖ₑ ∂(ν j - μ).variation := mul_le_of_le_one_left' hM
      _ ≤ _ := lintegral_mono fun x => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hb x)
  simpa only [sub_add_cancel, zero_add] using hError.add hTerm

end TiltedIsing.Impl.Reference
