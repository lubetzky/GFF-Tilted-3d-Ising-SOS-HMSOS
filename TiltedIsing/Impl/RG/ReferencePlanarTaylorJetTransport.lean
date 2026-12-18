-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import TiltedIsing.Impl.RG.ReferenceDensityVectorDensityIntegral
import Mathlib.Tactic

/-! # Interpolation measures for continuum Taylor jets

In the quadratic Taylor formula, each Hessian component is tested
against the measure obtained by integrating over the segment from the
pin to the retained displacement. Multiplying the input measure by
the two displacement coordinates before pushing forward preserves
coefficients on the collision diagonals.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The segment measure for the Taylor term with displacement factor `m`.
The interpolation weight is `(1-t)^k`. A quadratic jet uses `k = 1`
and the product of its two coordinate displacements. -/
@[expose] noncomputable def referencePlanar_p115_taylorJetMeasure
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [SMul ℝ E]
    (k : ℕ) (μ : VectorMeasure X ℂ) (u : X → E) (m : X → ℝ) :
    VectorMeasure E ℂ :=
  let interval := (volume : Measure ℝ).restrict (Ioc 0 1)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let ρ := interval.withDensityᵥ (fun _ => (1 : ℂ))
  let d := fun p : X × ℝ => (↑((1 - p.2)^k * m p.1) : ℂ)
  ((μ.prod ρ B).withDensity d B).map (fun p => p.2 • u p.1)

set_option backward.isDefEq.respectTransparency false in
/-- The Hessian test of a segment measure equals the iterated integral
of the corresponding directional Taylor term on the original pin.
Only the displacement factor has to be integrable. -/
theorem referencePlanar_p115_taylorJetMeasure_pair
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [SMul ℝ E] [MeasurableSMul₂ ℝ E]
    (k : ℕ) (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (u : X → E) (hu : Measurable u)
    (m : X → ℝ) (hm : Measurable m) (him : Integrable m μ.variation)
    (G : E → ℂ) (hG : Measurable G) (K : ℝ) (hK : ∀ y, ‖G y‖ ≤ K) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ y, G y ∂[B; referencePlanar_p115_taylorJetMeasure k μ u m]) =
      ∫ᵛ x, m x • (∫ t in Ioc (0 : ℝ) 1, (1 - t)^k • G (t • u x)) ∂[B; μ] := by
  intro B
  let interval := (volume : Measure ℝ).restrict (Ioc 0 1)
  let ρ := interval.withDensityᵥ (fun _ => (1 : ℂ))
  let ν := μ.prod ρ B
  let d := fun p : X × ℝ => (↑((1 - p.2)^k * m p.1) : ℂ)
  let T := fun p : X × ℝ => p.2 • u p.1
  have hρ : ρ.variation = interval := by
    unfold ρ
    rw [Measure.variation_withDensityᵥ (integrable_const _)]
    simp
  let _ : IsFiniteMeasure ρ.variation := hρ ▸ inferInstanceAs (IsFiniteMeasure interval)
  have hT : Measurable T := measurable_snd.smul (hu.comp measurable_fst)
  have hd : Measurable d :=
    Complex.continuous_ofReal.measurable.comp
      (((measurable_const.sub measurable_snd).pow_const k).mul (hm.comp measurable_fst))
  have ht : ∀ᵐ p : X × ℝ ∂μ.variation.prod interval, p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hdi : Integrable d (μ.variation.prod interval) := by
    refine ((him.comp_fst interval).norm).mono' hd.aestronglyMeasurable ?_
    filter_upwards [ht] with p hp
    change ‖(↑((1 - p.2)^k * m p.1) : ℂ)‖ ≤ ‖m p.1‖
    rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hp.2) _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1]))
  have hi : ν.Integrable d := by
    apply Integrable.prod_vectorMeasure
    simpa only [hρ] using hdi
  have hprod : Integrable (fun p : X × ℝ => G (T p) * d p) (μ.variation.prod ρ.variation) := by
    rw [hρ]
    refine (hdi.norm.const_mul K).mono' ((hG.comp hT).mul hd).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)
  change (∫ᵛ y, G y ∂[B; (ν.withDensity d B).map T]) = _
  rw [referenceUV_pair_weightedPushforward ν d hi T hT G hG K hK,
    VectorMeasure.integral_prod (B := B) (C := B) hprod (by intro x y z; simp [B]; ring)]
  apply VectorMeasure.integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hG' : Measurable (fun t : ℝ => G (t • u x)) :=
    hG.comp (measurable_id.smul_const _)
  let g (t : ℝ) := G (t • u x) * d (x,t)
  have hg : Measurable g :=
    hG'.mul (hd.comp (measurable_const.prodMk measurable_id))
  have hgBound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ‖g t‖ ≤ K * ‖m x‖ := by
    simp only [g, d, norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
    have hb : (1 - t)^k * |m x| ≤ |m x| :=
      mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1]))
    exact (mul_le_mul_of_nonneg_right (hK _) (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hb ((norm_nonneg _).trans (hK (t • u x))))
  let g₀ := (Ioc (0 : ℝ) 1).indicator g
  have hg₀ : Measurable g₀ := hg.indicator measurableSet_Ioc
  have hKg : 0 ≤ K * ‖m x‖ :=
    mul_nonneg ((norm_nonneg _).trans (hK (u x))) (norm_nonneg _)
  have hg₀Bound (t : ℝ) : ‖g₀ t‖ ≤ K * ‖m x‖ := by
    by_cases h : t ∈ Ioc (0 : ℝ) 1
    · simpa only [g₀, indicator_of_mem h] using hgBound t h
    · simpa only [g₀, indicator_of_notMem h, norm_zero] using hKg
  have he : g =ᵐ[interval] g₀ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    simp [g₀, ht]
  change (∫ᵛ t, g t ∂[B; ρ]) = _
  rw [VectorMeasure.integral_congr_ae (hρ.symm ▸ he),
    referenceDensity_integral_withDensityVec interval _ (integrable_const _) g₀ hg₀ _ hg₀Bound]
  simp only [mul_one]
  rw [integral_congr_ae he.symm]
  change (∫ t, g t ∂interval) = _
  have hmul : g = fun t => ((1-t)^k • G (t • u x)) * (m x : ℂ) := by
    funext t
    simp [g, d, Complex.real_smul, mul_assoc, mul_left_comm]
  rw [hmul, integral_mul_const, Complex.real_smul, mul_comm]

end TiltedIsing.Impl.RG
