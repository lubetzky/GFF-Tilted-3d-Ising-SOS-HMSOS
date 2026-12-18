-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryContactLimit
import TiltedIsing.Impl.Reference.PositionContactVariation
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import Mathlib.Tactic

/-! # Ordinary carry contacts of nonlocal plane words -/

public section

open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem slopeContact_tendsto_fixed
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f m : ℕ}
    (T : ι → {T : ℝ // 0 < T}) (hT : Tendsto (fun L => (T L).val) l atTop)
    {R κ : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hMass : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂U.variation) < ⊤)
    (a b : Fin f ⊕ Fin m) (axis : Fin 2) :
    let G (x : (Fin f ⊕ Fin m) → ℝ × ℝ) : ℂ :=
      (nativePositionQuadraticComponent (x b - x a) axis : ℂ)
    let F (L : ι) :=
      haveI : Fact (0 < (T L).val) := ⟨(T L).property⟩
      let g (x : (Fin f ⊕ Fin m) → ℝ × ℝ) : ℂ :=
        (nativePositionQuadraticComponent (referenceUV_wrapReanchor (T L).val a x b) axis : ℂ)
      (referenceUV_positiveWrap (T L).val a).piecewise (g ∘ referenceUV_wrapReanchor (T L).val a)
        (-(g ∘ referenceUV_wrapReanchor (T L).val a))
    U.Integrable G ∧ Tendsto (fun L => ∫ᵛ x, F L x ∂[ContinuousLinearMap.mul ℝ ℂ; U])
      l (𝓝 (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; U])) := by
  intro G F
  letI periodPos (L : ι) : Fact (0 < (T L).val) := ⟨(T L).property⟩
  let bound (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := ‖x b - x a‖
  have : Nonempty (Fin f ⊕ Fin m) := ⟨a⟩
  have hWeight : (∫⁻ x, referencePlanar_steinerWeight 0 (R • x) ∂U.variation) < ⊤ :=
    (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ 0 hκ (R • x))
      |>.trans_lt hMass
  have hIntegrable : Integrable bound U.variation := by
    have h := integrable_toReal_of_lintegral_ne_top
      ((referencePlanar_steinerWeight_measurable 0).comp (measurable_const_smul R)).aemeasurable
      hWeight.ne
    apply (h.const_mul R⁻¹).mono'
      (((measurable_pi_apply b).sub (measurable_pi_apply a)).norm.aestronglyMeasurable)
    refine ae_of_all _ fun x => ?_
    change ‖bound x‖ ≤ R⁻¹ * (referencePlanar_steinerWeight 0 (R • x)).toReal
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sub_le_inv_mul_steinerWeight_zero hR x a b
  refine ⟨hIntegrable.mono' (measurable_slopeComponent a b axis).aestronglyMeasurable
    (ae_of_all _ fun x => norm_nativePositionQuadraticComponent_le _ _), ?_⟩
  apply VectorMeasure.tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · exact Eventually.of_forall fun L =>
      (slopeTest_measurable_and_le (T L).val a b axis).1.aestronglyMeasurable
  · exact Eventually.of_forall fun L => ae_of_all _ fun x =>
      (norm_slopeTest_le (T L).val a b axis x).trans
        (norm_referenceUV_wrapReanchor_apply_le (T L).val a x b)
  · exact hIntegrable
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [hT.eventually (referenceUV_wrap_eventually_planar a x)] with L hL
    obtain ⟨hWrap, -, -, hx⟩ := hL (periodPos L)
    symm
    dsimp only [F]
    rw [Set.piecewise_eq_of_mem _ _ _ hx, Function.comp_apply,
      referenceUV_wrapReanchor_wrapReanchor, hWrap]
    rfl

/-- Taking the period to infinity in the ordinary carry gives the signed
plane contact of the same word. The first moment of the word pays for
the slope contact of a nonlocal quadratic at the UV seed. -/
theorem nativePositionOrdinaryCarryContact_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs)
    (T : ι → {T : ℝ // 0 < T}) (hT : Tendsto (fun L => (T L).val) l atTop)
    {R κ : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hMass : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂U.variation) < ⊤)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (lab : NativePositionLocalLabel 0) :
    Tendsto (fun L =>
      haveI : Fact (0 < (T L).val) := ⟨(T L).property⟩
      haveI : Fact (0 < R * (T L).val) := ⟨mul_pos hR (T L).property⟩
      nativePositionContactAmplitude trim (nativePositionTrimGeometryT (T L).val R hR) β ζ U lab)
      l (𝓝 (nativePositionContactAmplitude trim nativePositionTrimGeometryP β ζ U lab)) := by
  letI periodPos (L : ι) : Fact (0 < (T L).val) := ⟨(T L).property⟩
  letI scalePos (L : ι) : Fact (0 < R * (T L).val) := ⟨mul_pos hR (T L).property⟩
  by_cases hLab : nativePositionLocalWordLabels.degree 0 lab = 2
  · simp_rw [nativePositionContactAmplitude_eq_mul_undivided (ζ := ζ)]
    apply Tendsto.const_mul
    refine tendsto_nativePositionContactAmplitude_of_tests (l := l) (fun L => (T L).val) R hR
      trim β (fun _ => U) U lab hLab ?_ ?_
    · intro i
      apply VectorMeasure.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 1)
      · exact Eventually.of_forall fun L =>
          (measurable_const.piecewise (referenceUV_positiveWrap_measurable (T L).val (.inl i))
            measurable_const).aestronglyMeasurable
      · refine Eventually.of_forall fun L => ae_of_all _ fun x => ?_
        by_cases hx : x ∈ referenceUV_positiveWrap (T L).val (.inl i) <;>
          simp [Set.piecewise, hx]
      · exact integrable_const _
      · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
        filter_upwards [hT.eventually (referenceUV_wrap_eventually_planar (.inl i) x)] with L hL
        have hx : x ∈ referenceUV_positiveWrap (T L).val (.inl i) := (hL (periodPos L)).2.2.2
        rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · intro a b axis
      exact slopeContact_tendsto_fixed T hT hR hκ U hMass (.inl a) (.inl b) axis
  · cases trim with
    | keep h =>
      by_cases hf : f = nativePositionLocalWordLabels.degree 0 lab <;>
        simp only [nativePositionContactAmplitude, hf, dite_true, dite_false,
          NativePositionTrim.contactAmplitudes, List.map_nil, List.sum_nil, mul_zero] <;>
        exact tendsto_const_nhds
    | quadratic hf _ _ | slope hf _ _ =>
      have hne : f ≠ nativePositionLocalWordLabels.degree 0 lab := fun h => hLab (h.symm.trans hf)
      simp only [nativePositionContactAmplitude, dite_eq_right hne]
      exact tendsto_const_nhds
    | quartic hf _ hOrder =>
      refine nativePositionQuarticContact_tendsto_of_firstContact hf hOrder _ _ _ U β ζ lab ?_
      exact nativePositionFirstContact_tendsto_of_variation (.inl (Fin.cast hf.symm 0)) hR
        T hT (fun _ => U) U (by simpa using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ≥0∞)) l (𝓝 0)))
    | marked _ h _ => omega

end TiltedIsing.Impl.Reference.Packet7R1
