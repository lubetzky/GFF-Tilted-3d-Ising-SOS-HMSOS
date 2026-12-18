-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralFourierFactor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! # Hilbert–Schmidt budgets for the weighted retained Fourier factors -/

public section

open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

namespace TiltedIsing.Impl.RG

/-- Bessel controls the squared input-factor norm by the squared spatial
kernel mass. The factor and kernel use the unnormalized physical cell measure. -/
theorem referenceLatticeChiralFourierFactorRight_sq_bound {ι : Type*} [Fintype ι]
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ι → ℤ × ℤ) (hk : Function.Injective k) (g : ι → ℂ)
    (A : (ℝ × ℝ) → ℂ) (w : (ℝ × ℝ) → ℝ) (hw : Measurable w) :
    let μ := (volume : Measure (ℝ × ℝ)).restrict
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
    let V := referenceLatticeVolume B
    let G := fun z => (∑ l, g l * referenceLatticeChiralPhase B (k l) z) / (V : ℂ)
    let F := fun x y => (w x : ℂ)⁻¹ * G (y - x) * A y
    let v := referenceLatticeChiralFourierFactorRight B k g
      (fun p => referenceLatticeChiralFieldMoment B hB A p 0) w
    ∀ (D : ℝ), 0 ≤ D → Integrable A μ → Integrable (fun y => ‖A y‖ ^ 2) μ →
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖F x y‖ ^ 2) ∂μ ∂μ) ≤ ENNReal.ofReal D →
      MemLp v 2 μ ∧ (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ V * D := by
  classical
  intro μ V G F v D hDpos hA hA₂ hD
  have hV : 0 < V := referenceLatticeVolume_pos B hB
  have hP (l : ι) : Continuous (referenceLatticeChiralPhase B (k l)) := by
    unfold referenceLatticeChiralPhase momentumPairing
    fun_prop
  have hp (l : ι) (z : ℝ × ℝ) : ‖referenceLatticeChiralPhase B (k l) z‖ = 1 := by
    simp [referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
  have hG : Continuous G := (continuous_finsetSum _ fun l _ => (hP l).const_mul _).div_const _
  let d := (∑ l, ‖g l‖) / V
  have hGn (z : ℝ × ℝ) : ‖G z‖ ≤ d := by
    simp only [G, d, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV]
    exact div_le_div_of_nonneg_right
      ((norm_sum_le _ _).trans (by simp [hp])) hV.le
  have hFx (x : ℝ × ℝ) : Integrable (F x) μ := by
    refine hA.bdd_mul (c := ‖(w x : ℂ)⁻¹‖ * d)
      ((hG.comp (continuous_id.sub continuous_const)).const_mul _).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hGn _) (norm_nonneg _)
  have hFx₂ (x : ℝ × ℝ) : Integrable (fun y => ‖F x y‖ ^ 2) μ := by
    refine (hA₂.const_mul ((‖(w x : ℂ)⁻¹‖ * d) ^ 2)).mono' ((hFx x).norm.aestronglyMeasurable.pow _) ?_
    filter_upwards with y
    change ‖‖(w x : ℂ)⁻¹ * G (y - x) * A y‖ ^ 2‖ ≤
      (‖(w x : ℂ)⁻¹‖ * d) ^ 2 * ‖A y‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hGn _) (norm_nonneg _)
  have hv : Measurable v := by
    have hto : Continuous (@WithLp.toLp 2 (ι → ℂ)) := PiLp.continuous_toLp 2 _
    apply hto.measurable.comp
    apply Measurable.of_eval
    intro j
    exact ((Complex.continuous_ofReal.measurable.comp hw).inv).mul
      (Finset.measurable_sum _ fun l _ => ((hP l).star.const_mul _).measurable)
  have hpoint (x : ℝ × ℝ) : ‖v x‖ ^ 2 ≤ V * ∫ y, ‖F x y‖ ^ 2 ∂μ := by
    let a := fun j => ∫ y, conj (referenceLatticeChiralPhase B (k j) y) * F x y ∂μ
    have ha (j : ι) : v x j = a j :=
      referenceLatticeChiralFourierFactorRight_eq_moment B hB k g w A hA x j
    have h := referenceLatticeChiralPhase_cell_bessel B hB k hk (F x) (hFx x) (hFx₂ x)
    change V * (∑ j, ‖a j / (V : ℂ)‖ ^ 2) ≤ _ at h
    simp_rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV, div_pow, ← ha] at h
    rw [← Finset.sum_div, ← EuclideanSpace.norm_sq_eq, ← mul_div_assoc,
      div_le_iff₀ (by positivity : 0 < V ^ 2)] at h
    have hh := (mul_le_mul_iff_right₀ hV).mp (show V * ‖v x‖ ^ 2 ≤
        V * (V * ∫ y, ‖F x y‖ ^ 2 ∂μ) by
      calc
        _ ≤ (∫ y, ‖F x y‖ ^ 2 ∂μ) * V ^ 2 := h
        _ = _ := by ring)
    exact hh
  have hvenn : (∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (V * D) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal V * (∫⁻ y, ENNReal.ofReal (‖F x y‖ ^ 2) ∂μ) ∂μ := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (‖v x‖ ^ 2) ≤
          ENNReal.ofReal V * (∫⁻ y, ENNReal.ofReal (‖F x y‖ ^ 2) ∂μ)
        rw [← ofReal_integral_eq_lintegral_ofReal (hFx₂ x)
          (Filter.Eventually.of_forall fun y => sq_nonneg ‖F x y‖), ← ENNReal.ofReal_mul hV.le]
        exact ENNReal.ofReal_le_ofReal (hpoint x)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hV.le]
        gcongr
  have hv₂ : Integrable (fun x => ‖v x‖ ^ 2) μ :=
    ⟨(hv.norm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg ‖v x‖)).mpr
        (hvenn.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr hv₂, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hv₂
      (Filter.Eventually.of_forall fun x => sq_nonneg ‖v x‖),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hV.le hDpos)] at hvenn
  exact hvenn

end TiltedIsing.Impl.RG
