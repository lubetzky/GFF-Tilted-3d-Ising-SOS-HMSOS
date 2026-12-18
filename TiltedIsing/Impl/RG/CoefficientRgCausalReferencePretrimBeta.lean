-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceIntegrationAnalytic
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceChartAnalytic
import TiltedIsing.Impl.RG.JetKernelHistoryPolydiscBounds
import TiltedIsing.Impl.RG.JetKernelFlowBetaBound
import Mathlib.Tactic

/-! # Analyticity of the contracted reference output in the pretrim norm

The signed reference integration may vary in its activities and its
incoming and outgoing ratios (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]). The spatial norm still
uses the incoming scale, so the trimming estimate applies.
-/

public section

namespace TiltedIsing.Impl.RG

open Metric
open scoped ENNReal

/-- The contracted part of the actual reference integration, with a
varying outgoing normalization, is analytic in the full pretrim chart
on the same scalar disc as the incoming kernels. -/
theorem coefficientRgReferenceBeta_pretrim_analytic_of_shellControl
    (D : AdaptedInfraredCutoffData) (k : ℕ) (Q : JetKernelTreeNormParameters)
    (V : ℂ → JetKernel D.shell.p) (z : ℂ → ℕ → ℂ) (ζ : ℂ → ℂ) (c : ℂ)
    {R c₁ cΓ M : ℝ} (hκ : 0 ≤ Q.κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hgram : 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1 / 4)
    (hsmall : (c₁ / cΓ) * M ≤ 1)
    (hz : ∀ u ∈ ball c R, AnalyticAt ℂ (fun t => z t k) u ∧ ‖z u k‖ < 1)
    (hζ : ∀ u ∈ ball c R, AnalyticAt ℂ ζ u ∧ ‖ζ u - 1‖ ≤ 1 / 96)
    (hcoeff : ∀ u ∈ ball c R, ∀ n a x, AnalyticAt ℂ (fun t => (V t).value n a x) u)
    (hV : ∀ u ∈ ball c R, (V u).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal M)
    (hS : ∀ u ∈ ball c R, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (z u) true k)) Q.κ Q.s c₁ cΓ)) :
    let g (u : ℂ) := sourceRGShellPairing D (criticalComplexShells D (z u) true k)
    ∃ F : ℂ → JetKernelTreeFullSpace D.shell.p (coefficientRgPretrimParameters Q),
      AnalyticOnNhd ℂ F (ball c R) ∧
      ∀ u ∈ ball c R, (F u).val =
        (jetKernelCanonicalIntegration (fun _ => g u)).betaKernel k (ζ u) (V u) := by
  classical
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro g
  let G (u : ℂ) := jetKernelCanonicalIntegration (fun _ => g u)
  let B (u : ℂ) := (G u).betaKernel k (ζ u) (V u)
  let A := (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / Q.ρ) ^ 2 + 2 * (c₁ / cΓ) * M) * M
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hnorm (u : ℂ) (hu : u ∈ ball c R) :
      (B u).pretrimNorm Q.κ Q.ρ Q.s ≤ ENNReal.ofReal A := by
    let S := (hS u hu).some
    have hr := jetSharp_normalization_reserve (ζ u) (hζ u hu).2
    exact (G u).betaKernel_pretrimNorm_bound_of_oneStepNormEstimate k Q.κ Q.ρ Q.s c₁ cΓ
      jetKernelOneStepSelfConstant (1 / 96) (ζ u)
      (S.oneStepEstimate Q.ρ (1 / 96) (ζ u) Q.rho_pos le_rfl)
      (hζ u hu).2 (by linarith) Q.scale_pos.le hCs (V u) M hM (hV u hu)
      (div_pos hc₁ hcΓ).le hsmall
  have hReserve : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1 := by
    have h := jetSharp_normalization_reserve 1 (by norm_num)
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div] at h
    linarith
  obtain ⟨ha, _⟩ := coefficientRgReferenceIntegration_coeff_analytic_of_shellControl D k V z c
    hκ Q.rho_pos Q.scale_pos hc₁ hcΓ hM hReserve hsmall hz hcoeff hV hS
  let Qpre := coefficientRgPretrimParameters Q
  have hb (u : ℂ) (hu : u ∈ ball c R) : (B u).normAt Qpre.κ Qpre.ρ Qpre.s ≤ ENNReal.ofReal A := by
    change (B u).normAt (Real.sqrt 2 * Q.κ) Q.ρ (Q.s / 2) ≤ _
    rw [← (B u).pretrimNorm_eq_normAt_sqrt_two Q.κ Q.ρ Q.s]
    exact hnorm u hu
  let F (u : ℂ) : JetKernelTreeFullSpace D.shell.p Qpre :=
    if hu : u ∈ ball c R then ⟨B u, (hb u hu).trans_lt ENNReal.ofReal_lt_top⟩ else 0
  have hval (u : ℂ) (hu : u ∈ ball c R) : (F u).val = B u := by
    simp only [F, dite_eq_left hu]
  refine ⟨F, coefficientRgReferenceChart_analytic_of_coefficients Qpre F c (M := max A 0) ?_ ?_,
    hval⟩
  · intro n a x u hu
    have hζ0 : ζ u ≠ 0 := by
      intro he
      have hs := (hζ u hu).2
      rw [he] at hs
      norm_num at hs
    have hdiff :
        AnalyticAt ℂ (fun v => (ζ v)⁻¹ ^ ((n + 2) / 2) *
          (((G v).integration k (V v)).value (n + 2) a x - (V v).value (n + 2) a x)) u :=
      (((hζ u hu).1.inv hζ0).pow _).mul ((ha (n + 2) a x u hu).sub (hcoeff u hu _ a x))
    apply hdiff.congr
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv
    rw [hval v hv]
    simp only [B, JetKernelIntegration.integration, JetKernelIntegration.betaKernel,
      JetKernel.add, JetKernel.normalize]
    ring
  · intro u hu
    change ((F u).val.normAt Qpre.κ Qpre.ρ Qpre.s).toReal ≤ _
    rw [hval u hu]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb u hu)).trans_eq ENNReal.toReal_ofReal'

end TiltedIsing.Impl.RG
