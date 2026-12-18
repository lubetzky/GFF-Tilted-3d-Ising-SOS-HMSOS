-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier
public import TiltedIsing.Impl.RG.ReferenceUVSteinerTuples
import Mathlib.Tactic

/-! # First moment of the continuum source remainder -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Subtract the local bilinear at coincident relative coordinates. The
subtracted mass is the signed zero-momentum readout (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def centeredSourceMeasure
    {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ) (origin : X) :
    VectorMeasure X ℂ :=
  μ - VectorMeasure.dirac origin (μ univ)

/-- Integrating a locally subtracted source applies the signed test
difference before any modulus. This also applies to collision measures. -/
theorem centeredSourceMeasure_pair
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (origin : X)
    {test : X → ℂ} (htest : μ.Integrable test) :
    (∫ᵛ x, test x ∂[ContinuousLinearMap.mul ℝ ℂ; centeredSourceMeasure μ origin]) =
      ∫ᵛ x, test x - test origin ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  have hdirac : (VectorMeasure.dirac origin (μ univ)).Integrable test := by
    change Integrable test (VectorMeasure.dirac origin (μ univ)).variation
    rw [VectorMeasure.variation_dirac]
    exact (integrable_dirac (a := origin) (f := test) enorm_lt_top).smul_measure enorm_ne_top
  rw [centeredSourceMeasure, VectorMeasure.integral_sub_vectorMeasure htest hdirac,
    VectorMeasure.integral_dirac, VectorMeasure.integral_fun_sub htest (integrable_const _),
    VectorMeasure.integral_const]

/-- The contact removed by localization has zero first moment. The
first-moment budget of the original measure therefore pays the remainder. -/
theorem centeredSourceMeasure_moment_le
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : VectorMeasure X ℂ) (origin : X) (weight : X → ℝ≥0∞)
    (hweight : weight origin = 0) :
    (∫⁻ x, weight x ∂(centeredSourceMeasure μ origin).variation) ≤
      ∫⁻ x, weight x ∂μ.variation := by
  refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_eq ?_
  rw [lintegral_add_measure, VectorMeasure.variation_dirac, lintegral_smul_measure,
    lintegral_dirac, hweight, smul_zero, add_zero]

/-- A test whose change from the source origin is paid by a first moment
can be applied directly to the signed remainder. -/
theorem norm_centeredSourceMeasure_pair_le
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (origin : X)
    {test : X → ℂ} (htest : μ.Integrable test) {weight : X → ℝ}
    (hweight : Measurable weight) {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hchange : ∀ x, ‖test x - test origin‖ ≤ a * weight x)
    (hmoment : (∫⁻ x, ENNReal.ofReal (weight x) ∂μ.variation) ≤ ENNReal.ofReal B) :
    ‖∫ᵛ x, test x ∂[ContinuousLinearMap.mul ℝ ℂ; centeredSourceMeasure μ origin]‖ ≤
      a * B := by
  rw [centeredSourceMeasure_pair μ origin htest]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hB), ofReal_norm]
  calc
    _ ≤ ∫⁻ x, ‖test x - test origin‖ₑ ∂μ.variation := by
      simpa only [ContinuousLinearMap.opENorm_mul, one_mul] using
        (VectorMeasure.enorm_integral_le_lintegral_enorm
          (B := ContinuousLinearMap.mul ℝ ℂ) (μ := μ) (f := fun x => test x - test origin))
    _ ≤ ∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (weight x) ∂μ.variation :=
      lintegral_mono fun x => by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul ha]
        exact ENNReal.ofReal_le_ofReal (hchange x)
    _ ≤ _ := by
      rw [lintegral_const_mul _ hweight.ennreal_ofReal, ENNReal.ofReal_mul ha]
      gcongr

private theorem norm_momentumPairing_le (p x : ℝ × ℝ) :
    ‖momentumPairing p x‖ ≤ 2 * ‖p‖ * ‖x‖ := by
  simp only [momentumPairing, Real.norm_eq_abs, Prod.norm_def]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, add_mul]
  gcongr
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_max_right _ _
  · exact le_max_right _ _

/-- Fourier test in the two relative coordinates of the marked bilinear. -/
@[expose] noncomputable def sourceBilinearPhase (p q : ℝ × ℝ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  Complex.exp (Complex.I * ((momentumPairing p x.1 - momentumPairing q x.2 : ℝ) : ℂ))

/-- The continuum `(2,1)` remainder gains one power of the momentum
radius. The positions of the two fermions are relative to the marked
source. The factor two is for the maximum norm on the momentum pair
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem norm_centeredSourceMeasure_bilinearPhase_le
    (μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) [IsFiniteMeasure μ.variation]
    {s B : ℝ} (hB : 0 ≤ B) (p q : ℝ × ℝ) (hp : ‖p‖ ≤ s) (hq : ‖q‖ ≤ s)
    (hmoment : (∫⁻ x, ENNReal.ofReal (‖x.1‖ + ‖x.2‖) ∂μ.variation) ≤ ENNReal.ofReal B) :
    ‖∫ᵛ x, sourceBilinearPhase p q x
      ∂[ContinuousLinearMap.mul ℝ ℂ; centeredSourceMeasure μ 0]‖ ≤ 2 * s * B := by
  let phase := sourceBilinearPhase p q
  have hs : 0 ≤ s := (norm_nonneg p).trans hp
  have hphase : Continuous phase := by
    unfold phase sourceBilinearPhase momentumPairing
    fun_prop
  have hnorm (x) : ‖phase x‖ = 1 := by
    dsimp only [phase, sourceBilinearPhase]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hzero : phase 0 = 1 := by
    simp [phase, sourceBilinearPhase, momentumPairing]
  have hint : μ.Integrable phase :=
    Integrable.of_bound hphase.aestronglyMeasurable 1 (ae_of_all _ fun x => (hnorm x).le)
  have hbound (x : (ℝ × ℝ) × (ℝ × ℝ)) :
      ‖phase x - 1‖ ≤ (2 * s) * (‖x.1‖ + ‖x.2‖) := by
    unfold phase sourceBilinearPhase
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((norm_sub_le _ _).trans ?_)
    calc
      _ ≤ 2 * ‖p‖ * ‖x.1‖ + 2 * ‖q‖ * ‖x.2‖ :=
        add_le_add (norm_momentumPairing_le p x.1) (norm_momentumPairing_le q x.2)
      _ ≤ (2 * s) * (‖x.1‖ + ‖x.2‖) := by rw [mul_add]; gcongr
  exact norm_centeredSourceMeasure_pair_le μ 0 hint (by fun_prop)
    (mul_nonneg (by norm_num) hs) hB (fun x => by simpa only [hzero] using hbound x) hmoment

/-- Reanchor the ordered planar bilinear at its marked source. -/
@[expose] def sourceRelativePair (x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  (x (.inl 0) - x (.inr 0), x (.inl 1) - x (.inr 0))

/-- The native planar spatial weight pays the first moment of the
locally subtracted bilinear after moving the anchor from a fermion to
the source. The norm uses both ordered displacements (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem centeredSourceMeasure_relativePair_moment_le
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) {κ : ℝ} (hκ : 0 ≤ κ) :
    (∫⁻ y, ENNReal.ofReal (‖y.1‖ + ‖y.2‖)
      ∂(centeredSourceMeasure (μ.map sourceRelativePair) 0).variation) ≤
      ∫⁻ x, ENNReal.ofReal (referenceUV_steinerTupleWeight κ x) ∂μ.variation := by
  let weight (y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ := ENNReal.ofReal (‖y.1‖ + ‖y.2‖)
  have hmap : Measurable sourceRelativePair := by unfold sourceRelativePair; fun_prop
  refine (centeredSourceMeasure_moment_le _ 0 weight (by simp [weight])).trans ?_
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map (show Measurable weight by unfold weight; fun_prop) hmap]
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  classical
  let X := Finset.univ.image x
  have hX : X.Nonempty := Finset.univ_nonempty.image _
  let diameter := Metric.diam (X : Set (ℝ × ℝ))
  have hdiam (i : Fin 2) : ‖x (.inl i) - x (.inr 0)‖ ≤ diameter := by
    rw [← dist_eq_norm]
    apply Metric.dist_le_diam_of_mem X.finite_toSet.isBounded
    · exact Finset.mem_image_of_mem x (Finset.mem_univ _)
    · exact Finset.mem_image_of_mem x (Finset.mem_univ _)
  change ‖x (.inl 0) - x (.inr 0)‖ + ‖x (.inl 1) - x (.inr 0)‖ ≤
    (1 + diameter)^2 * Real.exp (2 * κ * referenceUV_steinerLength X)
  calc
    _ ≤ diameter + diameter := add_le_add (hdiam 0) (hdiam 1)
    _ ≤ (1 + diameter)^2 := by nlinarith [sq_nonneg diameter]
    _ ≤ _ := le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity [referenceUV_steinerLength_nonneg X hX]))

end TiltedIsing.Impl.Reference.Packet7R1
