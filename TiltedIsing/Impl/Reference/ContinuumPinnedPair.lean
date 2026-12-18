-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Tactic

/-! # Signed integration over incoming coefficients and pinned displacements -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem complex_withDensity_rnDeriv_variation {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] :
    μ.variation.withDensityᵥ (ComplexMeasure.rnDeriv μ μ.variation) = μ := by
  have hvanish {E : Set X} (hzero : μ.variation.toENNRealVectorMeasure E = 0) :
      μ E = 0 := by
    by_cases hE : MeasurableSet E
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hE] at hzero
      exact (VectorMeasure.variation_apply_eq_zero hE).mp hzero E (fun _ hx => hx) hE
    · exact μ.not_measurable hE
  have hre : ComplexMeasure.re μ ≪ᵥ μ.variation.toENNRealVectorMeasure := by
    intro E hE
    change (μ E).re = 0
    simp [hvanish hE]
  have him : ComplexMeasure.im μ ≪ᵥ μ.variation.toENNRealVectorMeasure := by
    intro E hE
    change (μ E).im = 0
    simp [hvanish hE]
  have h := ComplexMeasure.integrable_rnDeriv μ μ.variation
  ext E hE : 1
  rw [withDensityᵥ_apply h hE]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re h.integrableOn, RCLike.re_eq_complex_re]
    change (∫ x in E, (ComplexMeasure.re μ).rnDeriv μ.variation x ∂μ.variation) = (μ E).re
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hE,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ hre]
    rfl
  · rw [← RCLike.im_eq_complex_im, ← integral_im h.integrableOn, RCLike.im_eq_complex_im]
    change (∫ x in E, (ComplexMeasure.im μ).rnDeriv μ.variation x ∂μ.variation) = (μ E).im
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hE,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ him]
    rfl

private theorem enorm_complex_rnDeriv_variation {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] :
    (fun x => ‖ComplexMeasure.rnDeriv μ μ.variation x‖ₑ) =ᵐ[μ.variation] fun _ => 1 := by
  have hi := ComplexMeasure.integrable_rnDeriv μ μ.variation
  have he := Measure.variation_withDensityᵥ hi
  rw [complex_withDensity_rnDeriv_variation] at he
  apply (withDensity_eq_iff_of_sigmaFinite hi.aestronglyMeasurable.enorm
    aemeasurable_const).mp
  simpa using he.symm

/-- The pinned outgoing coefficient is the signed density on the product
with the placement measure, pushed to the retained positions. The
Radon–Nikodym factor carries the phase of the incoming coefficient and
allows the placement measure to have infinite total mass. -/
@[expose] noncomputable def pinnedHistoryPushforward {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (m : Measure Y) (D : X × Y → ℂ) (keep : X × Y → Z) :
    VectorMeasure Z ℂ :=
  ((μ.variation.prod m).withDensityᵥ (fun p => D p * ComplexMeasure.rnDeriv μ μ.variation p.1)).map keep

/-- An integrable signed history density over a relative placement measure
defines a finite-variation coefficient on any measurable retained slots.
Testing the coefficient integrates the same signed history with the test
pulled back, including when an incoming measure has atoms. The norm uses
the variation of the incoming coefficient product and the original
placement measure (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem pinnedHistoryPushforward_spec {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (D : X × Y → ℂ) (hm : Measurable D) (hi : Integrable D (μ.variation.prod m))
    (keep : X × Y → Z) (hk : Measurable keep) :
    let ν := pinnedHistoryPushforward μ m D keep
    IsFiniteMeasure ν.variation ∧
      (∀ w : Z → ℝ≥0∞, Measurable w →
        (∫⁻ z, w z ∂ν.variation) ≤ ∫⁻ p, ‖D p‖ₑ * w (keep p) ∂μ.variation.prod m) ∧
      ∀ (T : Z → ℂ), Measurable T → ∀ K : ℝ, (∀ z, ‖T z‖ ≤ K) →
        (∫ᵛ z, T z ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
          ∫ᵛ x, (∫ y, T (keep (x, y)) * D (x, y) ∂m)
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro ν
  let a := ComplexMeasure.rnDeriv μ μ.variation
  let M := μ.variation.prod m
  let F (p : X × Y) := D p * a p.1
  have ha : Measurable a := by
    apply measurable_of_re_im
    · exact SignedMeasure.measurable_rnDeriv _ _
    · exact SignedMeasure.measurable_rnDeriv _ _
  have hnorm : (fun p : X × Y => ‖a p.1‖ₑ) =ᵐ[M] fun _ => 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ.variation) (ν := m)).ae_eq_comp (enorm_complex_rnDeriv_variation μ)
  have hF : Measurable F := hm.mul (ha.comp measurable_fst)
  have hFD : (fun p => ‖F p‖ₑ) =ᵐ[M] (fun p => ‖D p‖ₑ) := by
    filter_upwards [hnorm] with p hp
    simp [F, enorm_mul, hp]
  have hFi : Integrable F M := ⟨hF.aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr (by rw [lintegral_congr_ae hFD]; exact hi.2)⟩
  have hvar : (M.withDensityᵥ F).variation = M.withDensity (fun p => ‖D p‖ₑ) := by
    rw [Measure.variation_withDensityᵥ hFi, withDensity_congr_ae hFD]
  have hfinite : IsFiniteMeasure (M.withDensityᵥ F).variation := by
    rw [hvar]
    exact ⟨by simpa [withDensity_apply _ MeasurableSet.univ] using
      hasFiniteIntegral_iff_enorm.mp hi.2⟩
  refine ⟨isFiniteMeasure_of_le _ VectorMeasure.variation_map_le, ?_, ?_⟩
  · intro w hw
    calc
      _ ≤ ∫⁻ z, w z ∂(M.withDensityᵥ F).variation.map keep :=
        lintegral_mono' VectorMeasure.variation_map_le le_rfl
      _ = _ := by
        rw [lintegral_map hw hk, hvar]
        change (∫⁻ p, (w ∘ keep) p ∂M.withDensity (fun p => ‖D p‖ₑ)) = _
        exact lintegral_withDensity_eq_lintegral_mul₀ hm.enorm.aemeasurable
          (hw.comp hk).aemeasurable
  · intro T hT K hK
    change (∫ᵛ z, T z ∂[ContinuousLinearMap.mul ℝ ℂ; (M.withDensityᵥ F).map keep]) = _
    rw [referenceUV_pair_projectedDensity M F hFi keep hk T hT K hK]
    let G (x : X) (y : Y) := T (keep (x, y)) * D (x, y)
    have hG : Measurable (Function.uncurry G) := (hT.comp hk).mul hm
    have hGi : Integrable (Function.uncurry G) M :=
      hi.bdd_mul (hT.comp hk).aestronglyMeasurable (ae_of_all _ fun p => hK (keep p))
    have hGF : Integrable (fun p : X × Y => G p.1 p.2 * a p.1) M := by
      exact (hFi.bdd_mul (hT.comp hk).aestronglyMeasurable
        (ae_of_all _ fun p => hK (keep p))).congr (ae_of_all _ fun p => by
          simp [G, F, mul_assoc])
    have hGa : Integrable (fun x => (∫ y, G x y ∂m) * a x) μ.variation := by
      simpa [integral_mul_const] using hGF.integral_prod_left
    have hpair := referenceUV_pair_withDensityᵥ_of_integrable μ.variation a
      (ComplexMeasure.integrable_rnDeriv _ _) (fun x => ∫ y, G x y ∂m)
      hG.stronglyMeasurable.integral_prod_right.measurable
      (by rw [complex_withDensity_rnDeriv_variation]; exact hGi.integral_prod_left) hGa
    rw [complex_withDensity_rnDeriv_variation] at hpair
    change (∫ p : X × Y, T (keep p) * F p ∂M) =
      ∫ᵛ x, (∫ y, G x y ∂m) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
    rw [hpair]
    calc
      _ = ∫ p : X × Y, G p.1 p.2 * a p.1 ∂M := by simp [F, G, mul_assoc]
      _ = _ := by rw [integral_prod _ hGF]; simp only [integral_mul_const]

/-- Changing the covariance density on a common pinned placement permits
subtracting the full signed densities before taking the outgoing variation
(the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem pinnedHistoryPushforward_sub_variation_le {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (D E : X × Y → ℂ) (hD : Measurable D) (hE : Measurable E)
    (hDi : Integrable D (μ.variation.prod m)) (hEi : Integrable E (μ.variation.prod m))
    (keep : X × Y → Z) (hk : Measurable keep) (w : Z → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ z, w z ∂(pinnedHistoryPushforward μ m D keep - pinnedHistoryPushforward μ m E keep).variation) ≤
      ∫⁻ p, ‖D p - E p‖ₑ * w (keep p) ∂μ.variation.prod m := by
  let a := ComplexMeasure.rnDeriv μ μ.variation
  let M := μ.variation.prod m
  have ha : Measurable a := by
    apply measurable_of_re_im
    · exact SignedMeasure.measurable_rnDeriv _ _
    · exact SignedMeasure.measurable_rnDeriv _ _
  have ha₁ : ∀ᵐ p : X × Y ∂M, ‖a p.1‖ ≤ 1 := by
    have h := (Measure.quasiMeasurePreserving_fst (μ := μ.variation) (ν := m)).ae_eq_comp
      (enorm_complex_rnDeriv_variation μ)
    filter_upwards [h] with p hp
    simpa only [Function.comp_apply, toReal_enorm, ENNReal.toReal_one] using
      le_of_eq (congrArg ENNReal.toReal hp)
  have hA : AEStronglyMeasurable (fun p : X × Y => a p.1) M :=
    (ha.comp measurable_fst).aestronglyMeasurable
  have hDi' : Integrable (fun p : X × Y => D p * a p.1) M := hDi.mul_bdd hA ha₁
  have hEi' : Integrable (fun p : X × Y => E p * a p.1) M := hEi.mul_bdd hA ha₁
  have heq : pinnedHistoryPushforward μ m (D - E) keep =
      pinnedHistoryPushforward μ m D keep - pinnedHistoryPushforward μ m E keep := by
    change (M.withDensityᵥ (fun p => (D p - E p) * a p.1)).map keep = _
    simp only [sub_mul]
    rw [withDensityᵥ_sub' hDi' hEi']
    exact map_sub (VectorMeasure.mapGm keep) _ _
  rw [← heq]
  exact (pinnedHistoryPushforward_spec μ m (D - E) (hD.sub hE) (hDi.sub hEi) keep hk).2.1 w hw

end TiltedIsing.Impl.Reference.Packet7R1
