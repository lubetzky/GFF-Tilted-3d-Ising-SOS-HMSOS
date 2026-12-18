-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarOrderRecurrence
public import TiltedIsing.Impl.RG.ReferenceUVTorusFreeScalarMass
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import Mathlib.Tactic

/-! # Summing the actual smoothed scalar recurrence -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- A bound on the free smoothed bubbles for both chiralities bounds
the order-zero mass of the actual two-source coefficient. -/
theorem referenceUV_torusSmoothedScalarOrderMass_zero_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ : ℝ) (B : ℝ≥0∞)
    (hB : ∀ ω, (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
      ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n ω) z‖ₑ) ≤ B) :
    referenceUV_torusSmoothedScalarOrderMass 0 L hL M h n v hv κ ≤ 4 * B := by
  classical
  unfold referenceUV_torusSmoothedScalarOrderMass
  calc
    _ ≤ ∑ _χ : Fin 2 → Bool, B := by
      refine Finset.sum_le_sum fun χ _ => ?_
      rw [referenceUV_torusSmoothedScalarCoefficient_free_eq L hL M h n v hv hev]
      split_ifs with heq
      · let F := referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n (χ 0))
        have hBub : Continuous (referenceUV_spatialBubble L hL M h n (χ 0)) := by
          unfold referenceUV_spatialBubble referenceUV_spatialBand
            referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
          fun_prop
        have hQ : Continuous (referenceUV_toSquareTorus L) :=
          ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
            ((AddCircle.continuous_mk' L).comp continuous_snd)
        have hF : Continuous F := by
          unfold F referenceUV_smoothBubble
          exact continuous_parametric_integral_of_continuous
            ((hBub.comp continuous_snd).mul (hv.comp (continuous_fst.sub
              (hQ.comp continuous_snd)))) (isCompact_closedBall _ _)
        have hFi : Integrable (fun z => (2 : ℂ)⁻¹ * F z)
            (volume : Measure (ReferenceUVSquareTorus L)) :=
          (continuous_const.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [Measure.variation_withDensityᵥ hFi,
          lintegral_withDensity_eq_lintegral_mul₀ hFi.aestronglyMeasurable.enorm
            (referenceUV_torusScalarEdgeWeight_measurable L κ).aemeasurable]
        refine (lintegral_mono fun z => ?_).trans (hB (χ 0))
        change ‖(2 : ℂ)⁻¹ * F z‖ₑ * _ ≤ _ * ‖F z‖ₑ
        rw [mul_comm ‖_‖ₑ, enorm_mul]
        apply mul_le_mul' le_rfl
        have ht : ‖((2 : ℂ)⁻¹)‖ₑ ≤ 1 := by
          rw [← ofReal_norm, norm_inv, Complex.norm_two, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
        exact mul_le_of_le_one_left' ht
      · rw [show (volume.withDensityᵥ (fun _ : ReferenceUVSquareTorus L => (0 : ℂ))) = 0
          from withDensityᵥ_zero, VectorMeasure.variation_zero, lintegral_zero_measure]
        exact bot_le
    _ = _ := by simp [nsmul_eq_mul]

/-- The four-source trace budget and the free bubble bound control
the full smoothed two-source series of the actual cutoff family. -/
theorem referenceUV_torusSmoothedScalarOrderSeries_le_of_fourSourceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (γ B T : ℝ≥0∞)
    (hB : ∀ ω, (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
      ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n ω) z‖ₑ) ≤ B)
    (hT : (∑' r, γ^r * referenceUV_torusFourSourceOrderMass r L hL M h n v κ) ≤ T) :
    let V := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation
    let U := 4*B + γ*(576 * ENNReal.ofReal C * V * T)
    γ*64*(2*U) ≤ 1/2 →
    (∑' r, γ^r * referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ 2*U := by
  intro V U hsmall
  let z (r : ℕ) := referenceUV_torusFourSourceOrderMass r L hL M h n v κ
  let A := 576 * ENNReal.ofReal C * V
  have ht : (∑' r, γ^r * (A*z r)) ≤ A*T := by
    simp_rw [show ∀ r, γ^r * (A*z r) = A*(γ^r*z r) by intro r; ac_rfl]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hT
  have hb : U + γ*64*(2*U)^2 ≤ 2*U := by
    have hq : γ*64*(2*U)^2 ≤ U := calc
      _ = (γ*64*(2*U))*(2*U) := by rw [pow_two]; ac_rfl
      _ ≤ (1/2 : ℝ≥0∞)*(2*U) := mul_le_mul' hsmall le_rfl
      _ = U := by
        rw [← mul_assoc, div_eq_mul_inv, one_mul,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    exact (add_le_add_right hq U).trans_eq (two_mul U).symm
  refine referenceUV_tsum_orderMass_le_of_convolution_recurrence _ (fun r => A*z r)
    γ 64 (4*B) (A*T) (2*U)
    (referenceUV_torusSmoothedScalarOrderMass_zero_le L hL M h n v hv hev κ B hB) ht hb ?_
  intro r
  have hr := referenceUV_torusSmoothedScalarOrderMass_succ_le r L hL M h n hM v hv hev C hC hbound κ hκ
  have he : 576 * ENNReal.ofReal C * z r * V = A*z r := by unfold A; ac_rfl
  exact hr.trans_eq (congrArg (· + _) he)

end TiltedIsing.Impl.RG
