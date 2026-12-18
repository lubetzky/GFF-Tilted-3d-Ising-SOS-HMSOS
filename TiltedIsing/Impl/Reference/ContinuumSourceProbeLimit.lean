-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumSourceMoment
import Mathlib.Tactic

/-! # The planar local source readout at a moving infrared mode -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- A Fourier readout on moving meshes tends to the signed local mass.
Total variation pays the difference of coefficient measures. The first
moment of the limiting measure pays the moving phase, uniformly in the
approach to zero (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem tendsto_sourceBilinearPhase_pair_at_zero {ι : Type*} {l : Filter ι}
    {μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ} [IsFiniteMeasure μ.variation]
    (μi : ι → VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ)
    [∀ i, IsFiniteMeasure (μi i).variation]
    (hμi : Tendsto (fun i => (μi i - μ).variation univ) l (𝓝 0)) {M : ℝ} (hM : 0 ≤ M)
    (hmoment : (∫⁻ x, ENNReal.ofReal (‖x.1‖ + ‖x.2‖) ∂μ.variation) ≤ ENNReal.ofReal M)
    {p q : ι → ℝ × ℝ} (hp : Tendsto p l (𝓝 0)) (hq : Tendsto q l (𝓝 0)) :
    Tendsto (fun i => ∫ᵛ x, sourceBilinearPhase (p i) (q i) x
      ∂[ContinuousLinearMap.mul ℝ ℂ; μi i]) l (𝓝 (μ univ)) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let φ (i : ι) := sourceBilinearPhase (p i) (q i)
  have hφ (i : ι) : Measurable (φ i) := by
    apply Continuous.measurable
    unfold φ sourceBilinearPhase TiltedIsing.Impl.RG.momentumPairing
    fun_prop
  have hnorm (i : ι) (x : (ℝ × ℝ) × (ℝ × ℝ)) : ‖φ i x‖ = 1 := by
    dsimp only [φ, sourceBilinearPhase]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hφ₀ (i : ι) : φ i 0 = 1 := by
    simp [φ, sourceBilinearPhase, TiltedIsing.Impl.RG.momentumPairing]
  have hbound {ν : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ} [IsFiniteMeasure ν.variation]
      (i : ι) : ν.Integrable (φ i) :=
    Integrable.of_bound (hφ i).aestronglyMeasurable 1 (ae_of_all _ fun x => (hnorm i x).le)
  have hvar : Tendsto (fun i => (μi i - μ).variation.real univ) l (𝓝 0) := by
    simpa only [Measure.real_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hμi
  have hpq : Tendsto (fun i => max ‖p i‖ ‖q i‖) l (𝓝 0) := by
    simpa only [norm_zero, max_self] using hp.norm.max hq.norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _)
    (Eventually.of_forall fun i => ?_)
    (by simpa using (hvar.const_mul ‖B‖).add ((hpq.const_mul 2).mul_const M))
  have hdiff : ‖(∫ᵛ x, φ i x ∂[B; μi i]) - (∫ᵛ x, φ i x ∂[B; μ])‖ ≤
      ‖B‖ * (μi i - μ).variation.real univ := by
    letI : IsFiniteMeasure (μi i - μ).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    rw [← VectorMeasure.integral_sub_vectorMeasure (hbound i) (hbound i)]
    simpa only [one_mul] using VectorMeasure.norm_integral_le_of_norm_le_const
      (B := B) (μ := μi i - μ) (Eventually.of_forall fun x => (hnorm i x).le)
  have hcenter : (∫ᵛ x, φ i x ∂[B; μ]) - μ univ =
      ∫ᵛ x, φ i x ∂[B; centeredSourceMeasure μ 0] := by
    rw [centeredSourceMeasure_pair μ 0 (hbound i), hφ₀ i,
      VectorMeasure.integral_fun_sub (hbound i) (integrable_const _), VectorMeasure.integral_const]
    simp [B]
  rw [show (∫ᵛ x, φ i x ∂[B; μi i]) - μ univ =
      ((∫ᵛ x, φ i x ∂[B; μi i]) - (∫ᵛ x, φ i x ∂[B; μ])) +
        ((∫ᵛ x, φ i x ∂[B; μ]) - μ univ) by abel]
  exact (norm_add_le _ _).trans (add_le_add hdiff (by
    rw [hcenter]
    exact norm_centeredSourceMeasure_bilinearPhase_le μ hM (p i) (q i)
      (le_max_left _ _) (le_max_right _ _) hmoment))

end TiltedIsing.Impl.Reference.Packet7R1
