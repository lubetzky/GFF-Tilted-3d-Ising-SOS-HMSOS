-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVScalarRiemann
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedTotalVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarTestLinear
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # The plane test of the actual smoothed quadratic ultraviolet scalar -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem wardUVIntegral_sub_le (μ ν : VectorMeasure (ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (F : (ℝ × ℝ) → ℂ) (hF : Measurable F) {D : ℝ} (hD : ∀ y, ‖F y‖ ≤ D) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    ‖(∫ᵛ y, F y ∂[B; μ]) - (∫ᵛ y, F y ∂[B; ν])‖ ≤
      D * ‖B‖ * (VectorMeasure.etvDist μ ν).toReal := by
  intro B
  have hi (η : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure η.variation] : η.Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable D (.of_forall hD)
  have : IsFiniteMeasure (μ - ν).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  rw [← VectorMeasure.integral_sub_vectorMeasure (hi μ) (hi ν)]
  exact VectorMeasure.norm_integral_le_of_norm_le_const (.of_forall hD)

/-- Taking the original-momentum Riemann sum commutes with the volume
limit of a finite signed measure converging in total variation. -/
theorem packet7C3WardUVPeriodicTest_integral_tendsto
    (s : ℝ) (φ : (ℝ × ℝ) → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (μ : Ici (1 : ℝ) → VectorMeasure (ℝ × ℝ) ℂ)
    (ν : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure ν.variation]
    (hμ : ∀ L, IsFiniteMeasure (μ L).variation)
    (hν : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0)) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    Tendsto (fun L : Ici (1 : ℝ) => ∫ᵛ y, packet7C3WardUVPeriodicTest s L.val φ y ∂[B; μ L])
      atTop (𝓝 (∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[B; ν])) := by
  intro B
  obtain ⟨hcont, hpt, D, hD, hbound⟩ := packet7C3WardUVPeriodicTest_tendsto s φ hφ hc
  let F (L : Ici (1 : ℝ)) := packet7C3WardUVPeriodicTest s L.val φ
  let U (L : Ici (1 : ℝ)) := ∫ᵛ y, F L y ∂[B; μ L]
  let V (L : Ici (1 : ℝ)) := ∫ᵛ y, F L y ∂[B; ν]
  have hV : Tendsto V atTop (𝓝 (∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[B; ν])) :=
    VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun _ => D)
      (.of_forall fun L => (hcont L).aestronglyMeasurable)
      (hbound.mono fun _ h => .of_forall h) (integrable_const D) (.of_forall hpt)
  have hnorm : Tendsto (fun L => ‖U L - V L‖) atTop (𝓝 0) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hν).const_mul (D * ‖B‖)
    simp only [ENNReal.toReal_zero, mul_zero] at h
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [hbound] with L hL
    let finiteUL := hμ L
    exact wardUVIntegral_sub_le (μ L) ν (F L) (hcont L).measurable hL
  have hdiff := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa only [zero_add] using (hdiff.add hV).congr (fun L => sub_add_cancel (U L) (V L))

end TiltedIsing.Impl.Reference
