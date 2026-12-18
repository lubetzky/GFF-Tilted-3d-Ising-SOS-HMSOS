-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCircularSampling
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingFourier
import all TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingTuple
import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingSpectrum
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Pinned Fourier sampling with independent slot radii -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Sample each slot at its own kernel and integrate the common translation. -/
@[expose] noncomputable def routeB_slotSample {m : ℕ} (k : Fin m → ℝ × ℝ → ℂ)
    (μ : VectorMeasure (Fin m → ℝ × ℝ) ℂ) (y : Fin m → ℤ × ℤ) : ℂ :=
  ∫ z : ℝ × ℝ, ∫ᵛ u, ∏ i, k i (z + u i - rgIntegerDisplacement (y i))
    ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

private theorem routeB_sampling_tuple_filter
    (n : ℕ) (d : Fin (n+1) → ℝ)
    (hd : ∀ i, 0 < d i) (hπ : ∀ i, 2 * d i < Real.pi) (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i : Fin n, ‖q i.succ‖ ≤ Real.pi) (hzero : ∑ i, q i = 0)
    (z : ℝ × ℝ) (u : Fin (n+1) → ℝ × ℝ) (hu : u 0 = 0) :
    let k (i : Fin (n+1)) := shellInverseFourierInterpolation (jetCircularSamplingCutoff (d i))
    let F (y : RGAnchoredPositionTuple n) :=
      ∏ i, k i (z + u i - rgIntegerDisplacement (y.val i)) *
        o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    (∑' y, F y) =
      ((∏ i : Fin n, jetCircularSamplingCutoff (d i.succ) (q i.succ)) *
        (k 0 z * o4WardSamplingPhase (-q 0) z)) *
        ∏ i, o4WardSamplingPhase (q i) (u i) := by
  intro k F
  let e := referencePlanar_anchoredEquiv n
  let A (i : Fin n) (a : ℤ × ℤ) := k i.succ (z + u i.succ - rgIntegerDisplacement a) *
    o4WardSamplingPhase (q i.succ) (rgIntegerDisplacement a)
  have hsite : rgIntegerDisplacement (0 : ℤ × ℤ) = 0 := by
    ext <;> simp [rgIntegerDisplacement]
  have hphase0 (v : ℝ × ℝ) : o4WardSamplingPhase v 0 = 1 := by
    simp [o4WardSamplingPhase, momentumPairing]
  have he (y : Fin n → ℤ × ℤ) : F (e y) = k 0 z * ∏ i, A i (y i) := by
    simp only [F, e, o4Ward_anchoredTuple_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hu, hsite, hphase0,
      add_zero, sub_zero, mul_one, A]
  obtain ⟨C, c, _, hc, hrow⟩ := jetCircularSampling_row_bound
  have hs (i : Fin n) : Summable (fun y => ‖A i y‖) := by
    apply Summable.of_enorm
    have he' (a : ℤ × ℤ) : ‖‖A i a‖‖ₑ = ‖k i.succ (z + u i.succ-rgIntegerDisplacement a)‖ₑ := by
      simp [← ofReal_norm, A, norm_mul, o4WardSamplingPhase_norm, abs_norm]
    simp_rw [he']
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    simpa only [k, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] using
      hrow 0 (d i.succ) le_rfl (hd i.succ).le (hd i.succ) (by linarith [hπ i.succ])
        0 le_rfl hc.le (z + u i.succ)
  have hTail : (∑ i : Fin n, q i.succ) = -(q 0) := by
    rw [Fin.sum_univ_succ] at hzero
    exact eq_neg_of_add_eq_zero_right hzero
  rw [← e.tsum_eq]
  simp only [he, tsum_mul_left, (ward_tsum_prod_eq n A hs).2]
  have hA (i : Fin n) : ∑' a, A i a =
      jetCircularSamplingCutoff (d i.succ) (q i.succ) *
        o4WardSamplingPhase (q i.succ) (z+u i.succ) :=
    (routeB_circularSampling_planeWave_filter (d i.succ) (hd i.succ) (hπ i.succ)
      _ _ (hq i)).tsum_eq
  simp only [hA, Finset.prod_mul_distrib, o4WardSamplingPhase_prod_translate, hTail]
  have hphase (v : Fin (n+1) → ℂ) (h : v 0 = 1) : (∏ i, v i) = ∏ i : Fin n, v i.succ := by
    rw [Fin.prod_univ_succ, h, one_mul]
  rw [hphase (fun i => o4WardSamplingPhase (q i) (u i)) (by rw [hu, hphase0])]
  ring

/-- Separate source-slot filters leave the root Fourier integral in
place. Each tail slot supplies its own exact multiplier. -/
theorem routeB_sampling_pinned_fourier
    (D : AdaptedInfraredCutoffData) (j n : ℕ) (d : Fin (n+1) → ℝ)
    (hd : ∀ i, 0 < d i) (hπ : ∀ i, 2 * d i < Real.pi)
    (hroot : d 0 = jetEnlargedSamplingRadius D j) (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i : Fin n, ‖q i.succ‖ ≤ Real.pi) (hzero : ∑ i, q i = 0)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let k (i : Fin (n+1)) := shellInverseFourierInterpolation (jetCircularSamplingCutoff (d i))
    let P (y : RGAnchoredPositionTuple n) := routeB_slotSample k μ y.val *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    Summable P ∧ (∑' y, P y) =
      (∏ i, jetCircularSamplingCutoff (d i) (q i)) *
        ∫ᵛ u, (∏ i, o4WardSamplingPhase (q i) (u i))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro k P
  let B := ContinuousLinearMap.mul ℝ ℂ
  let p (u : Fin (n+1) → ℝ × ℝ) := ∏ i, o4WardSamplingPhase (q i) (u i)
  let c := ∏ i : Fin n, jetCircularSamplingCutoff (d i.succ) (q i.succ)
  let a (z : ℝ × ℝ) := c * (k 0 z * o4WardSamplingPhase (-(q 0)) z)
  let Y := RGAnchoredPositionTuple n
  let F (y : Y) (v : (ℝ × ℝ) × (Fin (n+1) → ℝ × ℝ)) :=
    ∏ i, k i (v.1 + v.2 i - rgIntegerDisplacement (y.val i)) *
      o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
  have hk (i : Fin (n+1)) : Continuous (k i) := jetF54Sampling_continuous (d i) (hd i)
  have hk0 : k 0 = (jetF54SamplingKernel D).kernel D.shell j := by
    rw [o4Ward_f54Sampling_kernel_apply]
    simp only [k, hroot]
  have hm (y : Y) : Measurable (F y) := by
    apply Finset.measurable_prod
    intro i _
    have hm' : Measurable (fun v : (ℝ × ℝ) × (Fin (n+1) → ℝ × ℝ) =>
        v.1 + v.2 i - rgIntegerDisplacement (y.val i)) :=
      by fun_prop
    exact ((hk i).measurable.comp hm').mul_const _
  have hslice (y : Y) (z : ℝ × ℝ) : Measurable (fun u => F y (z,u)) :=
    (hm y).comp measurable_prodMk_left
  obtain ⟨C', c', _, hc', hrow⟩ := jetCircularSampling_row_bound
  let C := ENNReal.ofReal C'
  have hr (i : Fin (n+1)) (z : ℝ × ℝ) :
      (∑' y : ℤ × ℤ, ‖k i (z - rgIntegerDisplacement y)‖ₑ) ≤ C := by
    simpa only [k, C, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] using
      hrow 0 (d i) le_rfl (hd i).le (hd i) (by linarith [hπ i]) 0 le_rfl hc'.le z
  obtain ⟨C₀, hC₀, hrow₀⟩ := o4Ward_f54Sampling_row_bound
  have hrootMass : (∫⁻ z, ‖k 0 z‖ₑ) ≠ ⊤ := by
    rw [hk0]
    exact ne_top_of_le_ne_top hC₀ (hrow₀ D j).2
  have hbound (z : ℝ × ℝ) (u : Fin (n+1) → ℝ × ℝ) (hu : u 0 = 0) :
      (∑' y : Y, ‖F y (z,u)‖ₑ) ≤ ‖k 0 z‖ₑ * C^n := by
    let e := referencePlanar_anchoredEquiv n
    have hsite : rgIntegerDisplacement (0 : ℤ × ℤ) = 0 := by
      ext <;> simp [rgIntegerDisplacement]
    rw [← e.tsum_eq]
    have he (y : Fin n → ℤ × ℤ) :
        ‖F (e y) (z,u)‖ₑ = ‖k 0 z‖ₑ *
          ∏ i, ‖k i.succ (z + u i.succ - rgIntegerDisplacement (y i))‖ₑ := by
      simp only [F, e, o4Ward_anchoredTuple_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        hu, hsite, add_zero, sub_zero, ← ofReal_norm, norm_mul,
        o4WardSamplingPhase_norm, mul_one, norm_prod, ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [he, ENNReal.tsum_mul_left]
    apply mul_le_mul' le_rfl
    simpa using referencePlanar_tsum_pi_prod_le n
      (fun i y => ‖k i.succ (z + u i.succ - rgIntegerDisplacement y)‖ₑ)
      (fun _ => C) (fun i => hr i.succ (z + u i.succ))
  have hboundInt (z : ℝ × ℝ) :
      (∫⁻ u, ∑' y : Y, ‖F y (z,u)‖ₑ ∂μ.variation) ≤
        (‖k 0 z‖ₑ * C^n) * μ.variation Set.univ :=
    (lintegral_mono_ae (hpin.mono (hbound z))).trans_eq (lintegral_const _)
  have hboundFin (z : ℝ × ℝ) :
      (∑' y : Y, ∫⁻ u, ‖F y (z,u)‖ₑ ∂μ.variation) ≠ ⊤ := by
    rw [← lintegral_tsum fun y => (hslice y z).enorm.aemeasurable]
    exact ne_top_of_le_ne_top (by finiteness) (hboundInt z)
  have htot : (∑' y : Y, ∫⁻ z, ∫⁻ u, ‖F y (z,u)‖ₑ ∂μ.variation) ≠ ⊤ := by
    rw [referencePlanar_tsum_iterated_lintegral μ.variation _ (fun y => (hm y).enorm)]
    have ht : (∫⁻ z, (‖k 0 z‖ₑ * C^n) * μ.variation Set.univ) ≠ ⊤ := by
      simp_rw [mul_assoc]
      rw [lintegral_mul_const _ (hk 0).measurable.enorm]
      exact ENNReal.mul_ne_top hrootMass
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (by finiteness))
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
      μ.Integrable (fun u => ∏ i, k i (z+u i-rgIntegerDisplacement (y.val i))) := by
    have hmeas : Measurable (fun u : Fin (n+1) → ℝ × ℝ =>
        ∏ i, k i (z+u i-rgIntegerDisplacement (y.val i))) :=
      Finset.measurable_prod _ fun i _ =>
        (hk i).measurable.comp ((measurable_const.add (measurable_pi_apply i)).sub_const _)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have he (u : Fin (n+1) → ℝ × ℝ) :
        ‖∏ i, k i (z + u i - rgIntegerDisplacement (y.val i))‖ₑ = ‖F y (z,u)‖ₑ := by
      simp only [F, ← ofReal_norm, norm_prod, norm_mul, o4WardSamplingPhase_norm, mul_one]
    change (∫⁻ u, ‖∏ i, k i (z + u i - rgIntegerDisplacement (y.val i))‖ₑ ∂μ.variation) < ⊤
    simp_rw [he]
    exact (ENNReal.le_tsum y).trans_lt (lt_top_iff_ne_top.mpr (hboundFin z))
  have hOne (y : Y) :
      routeB_slotSample k μ y.val *
          (∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) =
        ∫ z, J y z := by
    let c := ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    have hp (z : ℝ × ℝ) :
        J y z = c * (∫ᵛ u, (∏ i, k i (z+u i-rgIntegerDisplacement (y.val i))) ∂[B; μ]) := by
      simp only [J, F, Finset.prod_mul_distrib]
      rw [← referenceUV_pair_const_mul μ _ (hLegs y z)]
      exact VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall (fun u => mul_comm _ _))
    simp only [hp, integral_const_mul, routeB_slotSample, B]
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
    exact routeB_sampling_tuple_filter n d hd hπ q hq hzero z u hu
  have ha : (∫ z, a z) = ∏ i, jetCircularSamplingCutoff (d i) (q i) := by
    have h := o4Ward_f54Sampling_anchor_integral_fullSpectrum D j (q 0)
    rw [← hk0, ← hroot] at h
    rw [Fin.prod_univ_succ, show (∫ z, a z) =
      c * ∫ z, k 0 z * o4WardSamplingPhase (-(q 0)) z by
        exact integral_const_mul _ _, show (∫ z, k 0 z * o4WardSamplingPhase (-(q 0)) z) =
          jetCircularSamplingCutoff (d 0) (q 0) from h, mul_comm]
  simp only [hz, integral_mul_const, ha, p, B]

end TiltedIsing.Impl.RG
