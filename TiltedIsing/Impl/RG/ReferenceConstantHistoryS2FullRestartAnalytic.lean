-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2FullStepAnalytic
public import TiltedIsing.Impl.RG.JetKernelJointCarry
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceChartAnalytic
import TiltedIsing.Impl.RG.JetKernelHistoryPolydiscBounds
import TiltedIsing.Impl.RG.JetKernelFlowBetaBound
import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import TiltedIsing.Impl.RG.JetKernelChartEvaluation
import Mathlib.Tactic

/-! # Analytic ordinary restart with its outgoing field normalization -/

public section

open Metric
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The contracted part of the actual ordinary integration, with a
varying outgoing normalization, is analytic in the full pretrim chart
on the same scalar disc as the incoming kernels. -/
private theorem physicalBeta_pretrim_analytic_of_shellControl
    (D : AdaptedInfraredCutoffData) (k : ℕ) (Q : JetKernelTreeNormParameters)
    (V : ℂ → JetKernel D.shell.p) (g : ℂ → JetKernelOneStepPairingData D.shell.p) (ζ : ℂ → ℂ) (c : ℂ)
    {R c₁ cΓ M : ℝ} (hκ : 0 ≤ Q.κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hgram : 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1 / 4)
    (hsmall : (c₁ / cΓ) * M ≤ 1)
    (hg : ∀ u ∈ ball c R, ∀ l m, AnalyticAt ℂ (fun t => (g t).value l m) u)
    (hζ : ∀ u ∈ ball c R, AnalyticAt ℂ ζ u ∧ ‖ζ u - 1‖ ≤ 1 / 96)
    (hcoeff : ∀ u ∈ ball c R, ∀ n a x, AnalyticAt ℂ (fun t => (V t).value n a x) u)
    (hV : ∀ u ∈ ball c R, (V u).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal M)
    (hS : ∀ u ∈ ball c R, Nonempty (JetKernelTreeShellControl (g u) Q.κ Q.s c₁ cΓ)) :
    ∃ F : ℂ → JetKernelTreeFullSpace D.shell.p (coefficientRgPretrimParameters Q),
      AnalyticOnNhd ℂ F (ball c R) ∧
      ∀ u ∈ ball c R, (F u).val =
        (jetKernelCanonicalIntegration (fun _ => g u)).betaKernel k (ζ u) (V u) := by
  classical
  let _ : JetSamplingKernel := jetF54SamplingKernel D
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
  obtain ⟨ha, _⟩ := coefficientRgPhysicalIntegration_coeff_analytic_of_shellControl k V g c
    hκ Q.rho_pos Q.scale_pos hc₁ hcΓ hM hReserve hsmall hg hcoeff hV hS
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

private theorem physicalTrimmedIntegration_eq
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D (k + 1))
    (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ) (l : JetLocalCoefficients)
    (I : JetKernelTreeFiniteSpace p Q) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hf : (G.betaKernel k ζ ((JetKernel.localize p Q.s l).add I.val)).FiniteAt Q.κ Q.ρ (Q.s / 2)) :
    let V := (JetKernel.localize p Q.s l).add I.val
    ((G.integration k V).normalize ζ).trim D (k + 1) =
      (I.val.normalize ζ).add ((G.betaKernel k ζ V).trim D (k + 1)) := by
  let L := JetKernel.localize p Q.s l
  intro V
  let B := G.betaKernel k ζ V
  have he : (G.integration k V).normalize ζ = (L.normalize ζ).add ((I.val.normalize ζ).add B) := by
    apply JetKernel.ext_value
    funext n a x
    simp only [V, B, L, JetKernelIntegration.integration, JetKernelIntegration.betaKernel,
      JetKernel.normalize, JetKernel.add, mul_add, add_assoc]
  have hIf : (I.val.normalize ζ).FiniteAt Q.κ Q.ρ (Q.s / 2) :=
    (I.property.1.carry_bound ζ hζ Q.κ Q.ρ Q.s hκ.le Q.rho_pos.le Q.scale_pos).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top I.property.2)
  have hIB := hIf.add hf (half_pos Q.scale_pos).le
  rw [he, JetKernel.trim_add_of_finiteAt (JetKernel.normalize_localize_finiteAt p Q.s l ζ Q.κ Q.ρ _)
    hIB hκ Q.rho_pos (half_pos Q.scale_pos) D (k + 1) hd, JetKernel.trim_normalize_localize,
    I.property.1.trim_add_normalize_eq B ζ Q.κ Q.ρ Q.s hκ Q.rho_pos Q.scale_pos I.property.2 hζ
      hf D (k + 1) hd]
  apply JetKernel.ext_value
  funext n a x
  exact zero_add _

/-- The actual normalized and trimmed ordinary output is analytic
in the next irrelevant chart along a scalar path. Both ratios and the
input may vary on the disc, with the same one-step reserves as for the
unmarked flow. -/
theorem coefficientRgPhysicalTrimmedStep_analytic_of_shellControl
    (D : AdaptedInfraredCutoffData) (k : ℕ) (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (l : ℂ → JetLocalCoefficients)
    (I : ℂ → JetKernelTreeFiniteSpace D.shell.p Q) (g : ℂ → JetKernelOneStepPairingData D.shell.p) (ζ : ℂ → ℂ) (c : ℂ)
    {R c₁ cΓ M cR : ℝ} (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hcR : 0 ≤ cR)
    (hgram : 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1 / 4) (hsmall : (c₁ / cΓ) * M ≤ 1)
    (hg : ∀ u ∈ ball c R, ∀ l m, AnalyticAt ℂ (fun t => (g t).value l m) u)
    (hζ : ∀ u ∈ ball c R, AnalyticAt ℂ ζ u ∧ ‖ζ u - 1‖ < 1 / 96)
    (hI : AnalyticOnNhd ℂ I (ball c R))
    (hlocal : ∀ u ∈ ball c R, ∀ n a x,
      AnalyticAt ℂ (fun t => (JetKernel.localize D.shell.p Q.s (l t)).value n a x) u)
    (hS : ∀ u ∈ ball c R, Nonempty (JetKernelTreeShellControl (g u) Q.κ Q.s c₁ cΓ))
    (htrim : ∀ K : JetKernel D.shell.p,
      (@JetKernel.trim (jetF54SamplingKernel D) _ K D.shell (k + 1)).normAt Q.κ Q.ρ (Q.s / 2) ≤
        ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)
    (hvalid : @JetSamplingKernel.Valid (jetF54SamplingKernel D) D.shell (k + 1)) :
    let V (u : ℂ) := (JetKernel.localize D.shell.p Q.s (l u)).add (I u).val
    (∀ u ∈ ball c R, (V u).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal M) →
    ∃ F : ℂ → JetKernelTreeFiniteSpace D.shell.p (jetKernelHalfNormParameters Q),
      AnalyticOnNhd ℂ F (ball c R) ∧
      ∀ u ∈ ball c R, (F u).val = @JetKernel.trim (jetF54SamplingKernel D) _
        (((jetKernelCanonicalIntegration (fun _ => g u)).integration k (V u)).normalize (ζ u))
        D.shell (k + 1) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro V hV
  have hVcoeff (u : ℂ) (hu : u ∈ ball c R) (n a x) :
      AnalyticAt ℂ (fun t => (V t).value n a x) u := by
    apply (hlocal u hu n a x).add
    rcases n with _ | _ | n
    · have hzero (t : ℂ) : (I t).val.value 0 a x = 0 := (I t).val.support 0 a (by omega) x
      rw [funext hzero]
      exact analyticAt_const
    · have hzero (t : ℂ) : (I t).val.value 1 a x = 0 := (I t).val.support 1 a (by omega) x
      rw [funext hzero]
      exact analyticAt_const
    · exact ((jetKernelChartEvaluation Q n a x).analyticAt (I u)).comp (hI u hu)
  obtain ⟨B, hBa, hB⟩ := physicalBeta_pretrim_analytic_of_shellControl D k Q
    V g ζ c hκ.le hc₁ hcΓ hM hgram hsmall hg (fun u hu => ⟨(hζ u hu).1, (hζ u hu).2.le⟩)
    hVcoeff hV hS
  let T := coefficientRgPretrimTrim D.shell.p Q hκ D.shell (k + 1) hvalid cR hcR htrim
  let A (u : ℂ) := jetKernelJointCarry D.shell.p Q hκ.le (I u, ζ u)
  have ha : AnalyticOnNhd ℂ A (ball c R) :=
    fun u hu => (jetKernelJointCarry_analyticAt D.shell.p Q hκ.le (I u) (ζ u) (hζ u hu).2).comp
      (f := fun t => (I t, ζ t)) ((hI u hu).prod (hζ u hu).1)
  refine ⟨fun u => A u + T (B u), fun u hu => (ha u hu).add ((T.analyticAt _).comp (hBa u hu)),
    fun u hu => ?_⟩
  change (A u).val.add (T (B u)).val = _
  have hf : (B u).val.pretrimNorm Q.κ Q.ρ Q.s < ⊤ := by
    rw [(B u).val.pretrimNorm_eq_normAt_sqrt_two Q.κ Q.ρ Q.s]
    exact (B u).property
  have hb := (B u).val.finiteAt_half_of_pretrimNorm_lt_top hκ.le Q.scale_pos.le hf
  have hv := hB u hu
  rw [hv] at hb
  rw [show (T (B u)).val = (B u).val.trim D.shell (k + 1) from
      coefficientRgPretrimTrim_val _ _ _ _ _ _ _ _ _ _,
    hv, show (A u).val = (I u).val.normalize (ζ u) from
      jetKernelJointCarry_kernel _ _ _ _ _ (hζ u hu).2]
  exact (physicalTrimmedIntegration_eq _ D.shell k hvalid Q hκ (l u) (I u) (ζ u) (hζ u hu).2.le hb).symm

end TiltedIsing.Impl.RG
