-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingTuple
import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingSpectrum
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Fourier transport of the pinned signed planar coefficient -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The signed zero-transfer pairing of the unprojected row is
the pinned continuum pairing with one multiplier per leg. -/
theorem o4Ward_f54Sampling_pinned_fourier_filter_of_tail
    (D : AdaptedInfraredCutoffData) (j n : ℕ) (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i : Fin n, ‖q i.succ‖ ≤ Real.pi) (hzero : ∑ i, q i = 0)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell j
    let P (y : RGAnchoredPositionTuple n) := referencePlanar_sampledValue k μ y.val *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    Summable P ∧ (∑' y, P y) =
      (∏ i, jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) (q i)) *
        ∫ᵛ u, (∏ i, o4WardSamplingPhase (q i) (u i))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro k P
  let B := ContinuousLinearMap.mul ℝ ℂ
  let p (u : Fin (n+1) → ℝ × ℝ) := ∏ i, o4WardSamplingPhase (q i) (u i)
  let c := ∏ i : Fin n, jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) (q i.succ)
  let a (z : ℝ × ℝ) := c * (k z * o4WardSamplingPhase (-(q 0)) z)
  let Y := RGAnchoredPositionTuple n
  let F (y : Y) (v : (ℝ × ℝ) × (Fin (n+1) → ℝ × ℝ)) :=
    ∏ i, k (v.1 + v.2 i - rgIntegerDisplacement (y.val i)) *
      o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
  have hk : Continuous k := (jetF54SamplingKernel D).continuous D.shell j
  have hm (y : Y) : Measurable (F y) := by
    apply Finset.measurable_prod
    intro i _
    have hm' : Measurable (fun v : (ℝ × ℝ) × (Fin (n+1) → ℝ × ℝ) =>
        v.1 + v.2 i - rgIntegerDisplacement (y.val i)) :=
      by fun_prop
    exact (hk.measurable.comp hm').mul_const _
  have hslice (y : Y) (z : ℝ × ℝ) : Measurable (fun u => F y (z,u)) :=
    (hm y).comp measurable_prodMk_left
  obtain ⟨C, hC, hrow⟩ := o4Ward_f54Sampling_row_bound
  have hbound (z : ℝ × ℝ) (u : Fin (n+1) → ℝ × ℝ) (hu : u 0 = 0) :
      (∑' y : Y, ‖F y (z,u)‖ₑ) ≤ ‖k z‖ₑ * C^n := by
    let e := referencePlanar_anchoredEquiv n
    have hsite : rgIntegerDisplacement (0 : ℤ × ℤ) = 0 := by
      ext <;> simp [rgIntegerDisplacement]
    rw [← e.tsum_eq]
    have he (y : Fin n → ℤ × ℤ) :
        ‖F (e y) (z,u)‖ₑ = ‖k z‖ₑ *
          ∏ i, ‖k (z + u i.succ - rgIntegerDisplacement (y i))‖ₑ := by
      simp only [F, e, o4Ward_anchoredTuple_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        hu, hsite, add_zero, sub_zero, ← ofReal_norm, norm_mul,
        o4WardSamplingPhase_norm, mul_one, norm_prod, ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [he, ENNReal.tsum_mul_left]
    apply mul_le_mul' le_rfl
    simpa using referencePlanar_tsum_pi_prod_le n
      (fun i y => ‖k (z + u i.succ - rgIntegerDisplacement y)‖ₑ)
      (fun _ => C) (fun i => (hrow D j).1 (z+u i.succ))
  have hboundInt (z : ℝ × ℝ) :
      (∫⁻ u, ∑' y : Y, ‖F y (z,u)‖ₑ ∂μ.variation) ≤
        (‖k z‖ₑ * C^n) * μ.variation Set.univ :=
    (lintegral_mono_ae (hpin.mono (hbound z))).trans_eq (lintegral_const _)
  have hboundFin (z : ℝ × ℝ) :
      (∑' y : Y, ∫⁻ u, ‖F y (z,u)‖ₑ ∂μ.variation) ≠ ⊤ := by
    rw [← lintegral_tsum fun y => (hslice y z).enorm.aemeasurable]
    exact ne_top_of_le_ne_top (by finiteness) (hboundInt z)
  have htot : (∑' y : Y, ∫⁻ z, ∫⁻ u, ‖F y (z,u)‖ₑ ∂μ.variation) ≠ ⊤ := by
    rw [referencePlanar_tsum_iterated_lintegral μ.variation _ (fun y => (hm y).enorm)]
    have ht : (∫⁻ z, (‖k z‖ₑ * C^n) * μ.variation Set.univ) ≠ ⊤ := by
      simp_rw [mul_assoc]
      rw [lintegral_mul_const _ hk.measurable.enorm]
      exact ENNReal.mul_ne_top (ne_top_of_le_ne_top hC (hrow D j).2)
        (by finiteness)
    exact ne_top_of_le_ne_top ht (lintegral_mono hboundInt)
  let J (y : Y) (z : ℝ × ℝ) := ∫ᵛ u, F y (z,u) ∂[B; μ]
  have hJm (y : Y) : StronglyMeasurable (J y) :=
    (hm y).stronglyMeasurable.integral_vectorMeasure_prod_right'
  have hBn : ‖B‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  have hJNorm (y : Y) (z : ℝ × ℝ) :
      ‖J y z‖ₑ ≤ ∫⁻ u, ‖F y (z,u)‖ₑ ∂μ.variation := by
    exact VectorMeasure.enorm_integral_le_lintegral_enorm.trans
      ((mul_le_mul' hBn le_rfl).trans_eq (one_mul _))
  have hJsum : (∑' y : Y, ∫⁻ z, ‖J y z‖ₑ) ≠ ⊤ :=
    ne_top_of_le_ne_top htot (ENNReal.tsum_le_tsum fun y => lintegral_mono (hJNorm y))
  have hLegs (y : Y) (z : ℝ × ℝ) :
      μ.Integrable (fun u => ∏ i, k (z+u i-rgIntegerDisplacement (y.val i))) := by
    have hmeas : Measurable (fun u : Fin (n+1) → ℝ × ℝ =>
        ∏ i, k (z+u i-rgIntegerDisplacement (y.val i))) :=
      Finset.measurable_prod _ fun i _ =>
        hk.measurable.comp ((measurable_const.add (measurable_pi_apply i)).sub_const _)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have he (u : Fin (n+1) → ℝ × ℝ) :
        ‖∏ i, k (z + u i - rgIntegerDisplacement (y.val i))‖ₑ = ‖F y (z,u)‖ₑ := by
      simp only [F, ← ofReal_norm, norm_prod, norm_mul, o4WardSamplingPhase_norm, mul_one]
    change (∫⁻ u, ‖∏ i, k (z + u i - rgIntegerDisplacement (y.val i))‖ₑ ∂μ.variation) < ⊤
    simp_rw [he]
    exact (ENNReal.le_tsum y).trans_lt (lt_top_iff_ne_top.mpr (hboundFin z))
  have hOne (y : Y) :
      referencePlanar_sampledValue k μ y.val *
          (∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) =
        ∫ z, J y z := by
    let c := ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    have hp (z : ℝ × ℝ) :
        J y z = c * (∫ᵛ u, (∏ i, k (z+u i-rgIntegerDisplacement (y.val i))) ∂[B; μ]) := by
      simp only [J, F, Finset.prod_mul_distrib]
      rw [← referenceUV_pair_const_mul μ _ (hLegs y z)]
      exact VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall (fun u => mul_comm _ _))
    simp only [hp, integral_const_mul, referencePlanar_sampledValue, B]
    exact mul_comm _ _
  have hP (y : Y) : P y = ∫ z, J y z := hOne y
  constructor
  · apply Summable.of_enorm
    simp only [hP]
    exact ne_top_of_le_ne_top hJsum
      (ENNReal.tsum_le_tsum fun y => enorm_integral_le_lintegral_enorm _)
  simp only [hP]
  rw [← integral_tsum (fun y => (hJm y).aestronglyMeasurable) hJsum]
  have hpInt : μ.Integrable p := by
    have hmeas : Measurable p := Finset.measurable_prod _ fun i _ =>
      (o4WardSamplingPhase_continuous (q i)).measurable.comp (measurable_pi_apply i)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => ?_)
    simp [p, norm_prod, o4WardSamplingPhase_norm]
  have hz (z : ℝ × ℝ) : (∑' y : Y, J y z) = a z * ∫ᵛ u, p u ∂[B; μ] := by
    show (∑' y : Y, ∫ᵛ u, F y (z,u) ∂[B; μ]) = a z * ∫ᵛ u, p u ∂[B; μ]
    rw [← VectorMeasure.integral_tsum (fun y => (hslice y z).aestronglyMeasurable)
      (hboundFin z), ← referenceUV_pair_const_mul μ p hpInt]
    apply VectorMeasure.integral_congr_ae
    filter_upwards [hpin] with u hu
    exact o4Ward_f54Sampling_tuple_filter_of_tail D j n q hq hzero z u hu
  have ha : (∫ z, a z) = ∏ i, jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) (q i) := by
    have h := o4Ward_f54Sampling_anchor_integral_fullSpectrum D j (q 0)
    simp only at h
    rw [Fin.prod_univ_succ, show (∫ z, a z) =
      c * ∫ z, k z * o4WardSamplingPhase (-(q 0)) z by
        exact integral_const_mul _ _, show (∫ z, k z * o4WardSamplingPhase (-(q 0)) z) =
          jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) (q 0) from h, mul_comm]
  simp only [hz, integral_mul_const, ha, p, B]

/-- The pinned continuum pairing on the central momentum square. -/
theorem o4Ward_f54Sampling_pinned_fourier_filter
    (D : AdaptedInfraredCutoffData) (j n : ℕ) (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i, ‖q i‖ ≤ Real.pi) (hzero : ∑ i, q i = 0)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell j
    let P (y : RGAnchoredPositionTuple n) := referencePlanar_sampledValue k μ y.val *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    Summable P ∧ (∑' y, P y) =
      (∏ i, jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) (q i)) *
        ∫ᵛ u, (∏ i, o4WardSamplingPhase (q i) (u i))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
  o4Ward_f54Sampling_pinned_fourier_filter_of_tail D j n q (fun i => hq i.succ) hzero μ hpin

/-- Inside the plateau the signed planar coefficient is reproduced
unchanged in every degree. -/
theorem o4Ward_f54Sampling_pinned_fourier
    (D : AdaptedInfraredCutoffData) (j n : ℕ) (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius D j) (hzero : ∑ i, q i = 0)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell j
    let P (y : RGAnchoredPositionTuple n) := referencePlanar_sampledValue k μ y.val *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    Summable P ∧ (∑' y, P y) =
      ∫ᵛ u, (∏ i, o4WardSamplingPhase (q i) (u i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  obtain ⟨hd, h⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hπ (i : Fin (n+1)) : ‖q i‖ ≤ Real.pi := by linarith [hq i]
  have hcut (i : Fin (n+1)) := o4Ward_f54Sampling_cutoff_eq_one D j (q i) (hq i)
  simpa only [hcut, Finset.prod_const_one, one_mul] using
    o4Ward_f54Sampling_pinned_fourier_filter D j n q hπ hzero μ hpin

end TiltedIsing.Impl.RG
