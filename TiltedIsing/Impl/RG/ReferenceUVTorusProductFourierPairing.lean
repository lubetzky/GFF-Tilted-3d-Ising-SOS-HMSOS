-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceTests
import Mathlib.Tactic

/-! # Complex Fourier pairings of the centered source product -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem integrable_bounded_test {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (g : X → ℂ) (hg : Measurable g)
    (K : ℝ) (hK : ∀ x, ‖g x‖ ≤ K) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable K (Filter.Eventually.of_forall hK)

/-- Testing one continuum joining operation gives an iterated position
integral, with the edge density in the displacement measure. -/
theorem referenceUV_joinCoefficients_complexPair_of_integrable
    {X Y G Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ) (m : Measure G)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (C : G → ℂ) (hC : Integrable C m)
    (restore : X × Y × G → Z) (hr : Measurable restore)
    (g : Z → ℂ) (hg : Measurable g) (K : ℝ) (hK : ∀ z, ‖g z‖ ≤ K) :
    (∫ᵛ z, g z ∂[ContinuousLinearMap.mul ℝ ℂ; (referenceUV_joinCoefficients μ ν m C restore)]) =
      ∫ᵛ x, (∫ᵛ y, (∫ᵛ t, g (restore (x,y,t)) ∂[ContinuousLinearMap.mul ℝ ℂ; m.withDensityᵥ C])
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let ρ := m.withDensityᵥ C
  let B := ContinuousLinearMap.mul ℝ ℂ
  have : IsFiniteMeasure ρ.variation := by
    unfold ρ
    rw [Measure.variation_withDensityᵥ hC]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using
      (show (∫⁻ x, ‖C x‖ₑ ∂m) < ⊤ from hC.2)⟩
  let ζ := μ.prod (ν.prod ρ B) B
  have hm := hg.comp hr
  have hi : ζ.Integrable (g ∘ restore) :=
    integrable_bounded_test _ _ hm K fun z => hK (restore z)
  change (∫ᵛ z, g z ∂[ContinuousLinearMap.mul ℝ ℂ; (ζ.map restore)]) =
    ∫ᵛ x, (∫ᵛ y, (∫ᵛ t, g (restore (x,y,t)) ∂[ContinuousLinearMap.mul ℝ ℂ; ρ]) ∂[B; ν]) ∂[B; μ]
  rw [VectorMeasure.integral_map hr hg.aestronglyMeasurable hi]
  have ho : Integrable (g ∘ restore) (μ.variation.prod (ν.prod ρ B).variation) :=
    integrable_bounded_test _ _ hm K fun z => hK (restore z)
  change (∫ᵛ z, (g ∘ restore) z ∂[ContinuousLinearMap.mul ℝ ℂ; μ.prod (ν.prod ρ B) B]) = _
  rw [VectorMeasure.integral_prod (A := B) (D := B)
    (B := B) (C := B) ho
    (by intro a b c; simp only [B, ContinuousLinearMap.mul_apply']; ring)]
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  have hinner : Integrable (fun z : Y × G => g (restore (x,z))) (ν.variation.prod ρ.variation) :=
    integrable_bounded_test _ _ (hm.comp (measurable_const.prodMk measurable_id)) K
      fun z => hK (restore (x,z))
  exact VectorMeasure.integral_prod (A := B) (D := B)
    (B := B) (C := B) hinner
    (by intro a b c; simp only [B, ContinuousLinearMap.mul_apply']; ring)

open scoped Classical in
/-- The centered coefficient pairs with the pulled-back phase-corrected
test on the original lift. -/
theorem referenceUV_wrappedCoefficientReanchor_complexPair
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hg : Measurable g)
    (K : ℝ) (hK : ∀ z, ‖g z‖ ≤ K) :
    (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor L j μ]) =
      ∫ᵛ x, ((referenceUV_positiveWrap L j).piecewise
        (g ∘ referenceUV_wrapReanchor L j) (-(g ∘ referenceUV_wrapReanchor L j))) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  let S := referenceUV_positiveWrap L j
  let p := referenceUV_wrapReanchor L j
  let b := g ∘ p
  let d := S.piecewise b (-b)
  let η := μ.restrict S - μ.restrict Sᶜ
  have hp : Measurable p := referenceUV_wrapReanchor_measurable L j
  have hs : MeasurableSet S := referenceUV_positiveWrap_measurable L j
  have hb : Measurable b := hg.comp hp
  have hI (τ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure τ.variation] : τ.Integrable b :=
    integrable_bounded_test _ b hb K (fun z => hK (p z))
  have : IsFiniteMeasure η.variation := by
    unfold η
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  change (∫ᵛ z, g z ∂[ContinuousLinearMap.mul ℝ ℂ; η.map p]) = ∫ᵛ z, d z ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  rw [VectorMeasure.integral_map hp hg.aestronglyMeasurable (hI η)]
  change (∫ᵛ z, b z ∂[ContinuousLinearMap.mul ℝ ℂ; μ.restrict S - μ.restrict Sᶜ]) = _
  rw [VectorMeasure.integral_sub_vectorMeasure (hI _) (hI _)]
  have hd : μ.Integrable d :=
    integrable_bounded_test _ d (hb.piecewise hs hb.neg) K (fun x => by
      by_cases hx : x ∈ S <;> simpa [d, hx, b] using hK (p x))
  rw [← VectorMeasure.setIntegral_add_compl hs hd,
    VectorMeasure.setIntegral_congr_fun (show Set.EqOn d b S from fun x hx =>
      Set.piecewise_eq_of_mem _ _ _ hx),
    VectorMeasure.setIntegral_congr_fun (show Set.EqOn d (-b) Sᶜ from fun x hx =>
      Set.piecewise_eq_of_notMem _ _ _ hx), VectorMeasure.integral_neg, sub_eq_add_neg]

open scoped Classical in
/-- The centered torus source product pairs by iterated integration,
with the outgoing fermion character on the surviving test. -/
theorem referenceUV_torusSourceProductPinned_complexPair_of_integrable
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (g : ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) → ℂ)
    (hg : Measurable g) (K : ℝ) (hK : ∀ z, ‖g z‖ ≤ K)
    (hC : Integrable (fun d => v (referenceUV_toSquareTorus L (-d)))
      (volume.restrict (Metric.closedBall 0 (L/2)))) :
    let C := fun d => v (referenceUV_toSquareTorus L (-d))
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let b := g ∘ referenceUV_wrapReanchor L j
    let gp := (referenceUV_positiveWrap L j).piecewise b (-b)
    (∫ᵛ z, g z ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusSourceProductPinned L v j μ ν]) =
      ∫ᵛ x, (∫ᵛ y, (∫ᵛ d, gp (referenceUV_restoreSourceProduct j (x,y,d)) ∂[ContinuousLinearMap.mul ℝ ℂ; m.withDensityᵥ C])
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  let C := fun d => v (referenceUV_toSquareTorus L (-d))
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let b := g ∘ referenceUV_wrapReanchor L j
  let gp := (referenceUV_positiveWrap L j).piecewise b (-b)
  have hμν : IsFiniteMeasure (referenceUV_torusSourceProductOnChart L v j μ ν).variation :=
    referenceUV_joinCoefficients_finite μ ν m C hC (referenceUV_restoreSourceProduct j)
  have hb : Measurable b := hg.comp (referenceUV_wrapReanchor_measurable L j)
  have hp : Measurable gp := hb.piecewise (referenceUV_positiveWrap_measurable L j) hb.neg
  have hgp (x) : ‖gp x‖ ≤ K := by
    by_cases hx : x ∈ referenceUV_positiveWrap L j <;>
      simpa [gp, hx, b] using hK (referenceUV_wrapReanchor L j x)
  dsimp only
  unfold referenceUV_torusSourceProductPinned
  rw [referenceUV_wrappedCoefficientReanchor_complexPair L j _ g hg K hK]
  exact referenceUV_joinCoefficients_complexPair_of_integrable μ ν m C hC
    (referenceUV_restoreSourceProduct j) (referenceUV_restoreSourceProduct_measurable j)
    gp hp K hgp

end TiltedIsing.Impl.RG
