-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2FullRestartAnalytic
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceChartAnalytic
import TiltedIsing.Impl.RG.JetKernelAdmissibleHistoryPoint
import TiltedIsing.Impl.RG.JetKernelChartEvaluation
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksFlow
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import Mathlib.Tactic

/-! # Analyticity of the signed output with a varying shell -/

public section

open Metric
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem physicalPath_input_analytic
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants) (k : ℕ)
    (H : ℂ → JetKernelPrescribedHistory) (I : ℂ → JetKernelTreeFlowSpace D.shell.p C D.shell k)
    {u : ℂ} (hI : AnalyticAt ℂ I u)
    (hL : ∀ n a x, AnalyticAt ℂ (fun t =>
      (JetKernel.localize D.shell.p (infraredScale D.shell k) ((H t).localCoefficients k)).value n a x) u)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    AnalyticAt ℂ (fun t =>
      ((JetKernel.localize D.shell.p (infraredScale D.shell k) ((H t).localCoefficients k)).add
        (I t).val).value n a x) u := by
  apply (hL n a x).add
  rcases n with _ | _ | n
  · have hzero (t : ℂ) : (I t).val.value 0 a x = 0 := (I t).val.support 0 a (by omega) x
    rw [funext hzero]
    exact analyticAt_const
  · have hzero (t : ℂ) : (I t).val.value 1 a x = 0 := (I t).val.support 1 a (by omega) x
    rw [funext hzero]
    exact analyticAt_const
  · exact ((jetKernelChartEvaluation (jetKernelTreeFlowNormParameters C D.shell k) n a x).analyticAt
      (I u)).comp hI

private theorem physicalFlowInput_norm_le
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (g : ℕ → JetKernelOneStepPairingData D.shell.p) (H : JetKernelPrescribedHistory)
    (V : JetKernel D.shell.p) (j : ℕ)
    (S : ∀ k ≤ j, Nonempty (JetKernelTreeShellControl (g k) C.κ (infraredScale D.shell k) C.c₁ C.cΓ))
    (hV : (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * C.ε₀))
    (hL : ∀ k ≤ j, ((H.localCoefficients k).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ k ≤ j, ‖H.normalization k - 1‖ ≤ C.ε₀) :
    ∀ k ≤ j, (@JetKernelIntegration.flowInput (jetF54SamplingKernel D) _
      (jetKernelCanonicalIntegration g) D.shell H V k).normAt
        C.κ C.ρ (infraredScale D.shell k) ≤ ENNReal.ofReal C.inputRadius := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  let G := jetKernelCanonicalIntegration g
  have hf : (V.trim D.shell 0).FiniteAt C.κ C.ρ (infraredScale D.shell 0) := by
    rw [coefficientRgReferenceSampler_trim D]
    exact hV.trans_lt ENNReal.ofReal_lt_top
  let I : JetKernelTreeFlowSpace D.shell.p C D.shell 0 := ⟨V.trim D.shell 0, V.trim_isIrrelevant D.shell 0, hf⟩
  have hI : ‖I‖ ≤ 3 * C.cS * C.ε₀ := by
    change ((V.trim D.shell 0).normAt C.κ C.ρ (infraredScale D.shell 0)).toReal ≤ _
    rw [coefficientRgReferenceSampler_trim D]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity [C.cS_pos, C.epsilon_pos]) hV
  obtain ⟨hinput, _⟩ := jetKernelFiniteHistoryMap_admissible_point C bounds g D.shell H j
    (fun i hi => (S i hi).some) (fun i _ => coefficientRgReferenceSampler_valid D (i + 1))
    (fun i _ => bounds.trim_bound D.shell i (coefficientRgReferenceSampler_valid D (i + 1)) _)
    I hI hL hζ
  intro k hk
  have h := hinput k hk
  change ((JetKernel.localize D.shell.p (infraredScale D.shell k) (H.localCoefficients k)).add
    (jetFlowFromWithSampling G D.shell H (V.trim D.shell 0) k)).normAt _ _ _ ≤ _ at h
  rwa [jetFlowFrom_eq_irrelevantFlowWithSampling, coefficientRgReferenceSampler_flow] at h

set_option backward.isDefEq.respectTransparency false in
/-- An analytic path of local histories and signed shell pairings gives
an analytic full sampled output at every finite scale with the same
input reserve and scalar disc. The initial trim is the one of the
specified interaction. The terminal readout includes its actual field
ratio and the propagated local carry (Theorem 5.17 [`thm:conditional-renormalized-trees`]; §5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgPhysicalOutput_analytic_of_shellControl
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (V : JetKernel D.shell.p) (hV : (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * C.ε₀))
    (g : ℂ → ℕ → JetKernelOneStepPairingData D.shell.p)
    (H : ℂ → JetKernelPrescribedHistory) (j : ℕ) (c : ℂ) {R : ℝ}
    (hg : ∀ u ∈ ball c R, ∀ k ≤ j, ∀ l m, AnalyticAt ℂ (fun t => (g t k).value l m) u)
    (hS : ∀ u ∈ ball c R, ∀ k ≤ j, Nonempty
      (JetKernelTreeShellControl (g u k) C.κ (infraredScale D.shell k) C.c₁ C.cΓ))
    (hL : ∀ u ∈ ball c R, ∀ k ≤ j,
      ((H u).localCoefficients k).magnitude.val ≤ C.ε₀ ∧
      ∀ n a x, AnalyticAt ℂ (fun t =>
        (JetKernel.localize D.shell.p (infraredScale D.shell k) ((H t).localCoefficients k)).value n a x) u)
    (hζ : ∀ u ∈ ball c R, ∀ k ≤ j, ‖(H u).normalization k - 1‖ ≤ C.ε₀ ∧
      AnalyticAt ℂ (fun t => (H t).normalization k) u) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let G (u : ℂ) := jetKernelCanonicalIntegration (g u)
    AnalyticOnNhd ℂ (fun u => jetFlowLocalEncode
      (((G u).integration j ((G u).flowInput D.shell (H u) V j)).normalize
        ((H u).normalization j) |>.localReadout (infraredScale D.shell (j + 1)))) (ball c R) := by
  classical
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  dsimp only
  let G (u : ℂ) := jetKernelCanonicalIntegration (g u)
  have hM : 0 ≤ C.inputRadius := by
    simpa using jetFlowConstants_input_norm_radius C 0 0 le_rfl C.epsilon_pos.le le_rfl
      (by rw [mul_zero]) 0
  have hR := (jetFlowConstants_inputRadius_small C (@JetFlowCalculusBounds.cR_ge_one coefficientRgReferenceSampler C bounds)).le
  have hκ := C.κ_pos
  have hρ := zero_lt_one.trans_le C.rho_ge_one
  have hgram : 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 / 4 := C.gram_reserve.trans (by norm_num)
  have hsmall u hu k hk := physicalFlowInput_norm_le D C bounds (g u) (H u) V j
    (hS u hu) hV (fun i hi => (hL u hu i hi).1) (fun i hi => (hζ u hu i hi).1) k hk
  have hζ' (u : ℂ) (hu : u ∈ ball c R) (k : ℕ) (hk : k ≤ j) :
      AnalyticAt ℂ (fun t => (H t).normalization k) u ∧ ‖(H u).normalization k - 1‖ < 1 / 96 := by
    refine ⟨(hζ u hu k hk).2, ?_⟩
    have hb := (hζ u hu k hk).1.trans (@JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds)
    linarith
  have hpref (k : ℕ) (hk : k ≤ j) :
      ∃ I : ℂ → JetKernelTreeFlowSpace D.shell.p C D.shell k,
        AnalyticOnNhd ℂ I (ball c R) ∧
        ∀ u ∈ ball c R, (I u).val = (G u).irrelevantFlow D.shell (H u) V k := by
    induction k with
    | zero =>
      let I : JetKernelTreeFlowSpace D.shell.p C D.shell 0 := ⟨V.trim D.shell 0, V.trim_isIrrelevant D.shell 0,
        hV.trans_lt ENNReal.ofReal_lt_top⟩
      exact ⟨fun _ => I, fun _ _ => analyticAt_const, fun _ _ => rfl⟩
    | succ k ih =>
      have hk' := k.le_succ.trans hk
      obtain ⟨I, hI, hval⟩ := ih hk'
      let Q := jetKernelTreeFlowNormParameters C D.shell k
      have ht (K : JetKernel D.shell.p) :
          (K.trim D.shell (k + 1)).normAt Q.κ Q.ρ (Q.s / 2) ≤
            ENNReal.ofReal C.cR * K.pretrimNorm Q.κ Q.ρ Q.s := by
        rw [← coefficientRgReferenceSampler_trim D K (k + 1)]
        simpa only [Q, jetKernelTreeFlowNormParameters, infraredScale_succ] using
          @JetFlowCalculusBounds.trim_bound coefficientRgReferenceSampler C bounds D.shell k
            (coefficientRgReferenceSampler_valid D (k + 1)) D.shell.p K
      obtain ⟨F, hF, hstep⟩ := coefficientRgPhysicalTrimmedStep_analytic_of_shellControl
        D k Q hκ (fun u => (H u).localCoefficients k) I (fun u => g u k)
        (fun u => (H u).normalization k) c C.c₁_pos C.cΓ_pos hM
        (zero_le_one.trans (@JetFlowCalculusBounds.cR_ge_one coefficientRgReferenceSampler C bounds)) hgram hR
        (fun u hu => hg u hu k hk') (fun u hu => hζ' u hu k hk') hI
        (fun u hu => (hL u hu k hk').2) (fun u hu => hS u hu k hk')
        ht (jetF54SamplingKernel_valid D (k + 1)) (fun u hu => by
          dsimp only
          rw [hval u hu]
          exact hsmall u hu k hk')
      let A := jetKernelNextScaleIsometry D.shell.p C D.shell k
      refine ⟨fun u => A (F u),
        fun u hu => (A.toContinuousLinearMap.analyticAt _).comp (hF u hu), fun u hu => ?_⟩
      change (jetKernelNextScaleValue D.shell.p C D.shell k (F u)).val = _
      rw [jetKernelNextScaleValue_val, hstep u hu]
      dsimp only
      rw [hval u hu,
        ← jetKernelTree_integration_eq_of_shell_eq (fun _ => g u k) (g u) k rfl,
        JetKernelIntegration.irrelevantFlow_succ, JetKernelIntegration.flowOutput,
        JetKernelIntegration.flowInput]
      rfl
  obtain ⟨I, hI, hIv⟩ := hpref j le_rfl
  let Q := jetKernelTreeFlowNormParameters C D.shell j
  let Q' := jetKernelHalfNormParameters Q
  let L (u : ℂ) := JetKernel.localize D.shell.p Q.s ((H u).localCoefficients j)
  let W (u : ℂ) := (L u).add (I u).val
  have hW (u : ℂ) (hu : u ∈ ball c R) : (W u).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal C.inputRadius := by
    dsimp only [W]
    rw [hIv u hu]
    exact hsmall u hu j le_rfl
  have hReserve : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    have h := jetSharp_normalization_reserve 1 (by norm_num)
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div] at h
    linarith only [h, hgram]
  obtain ⟨hcoeff, hnorm⟩ := coefficientRgPhysicalIntegration_coeff_analytic_of_shellControl
    j W (fun u => g u j) c hκ.le hρ Q.scale_pos C.c₁_pos C.cΓ_pos hM hReserve hR
    (fun u hu => hg u hu j le_rfl)
    (fun u hu => physicalPath_input_analytic D C j H I (hI u hu) (hL u hu j le_rfl).2)
    hW (fun u hu => hS u hu j le_rfl)
  let U (u : ℂ) := (jetKernelCanonicalIntegration (fun _ => g u j)).integration j (W u)
  let B := 2 * C.inputRadius +
    (4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2 * C.inputRadius +
      2 * (C.c₁ / C.cΓ) * C.inputRadius ^ 2)
  let F (u : ℂ) : JetKernelTreeFullSpace D.shell.p Q' :=
    if hu : u ∈ ball c R then ⟨U u, (hnorm u hu).trans_lt ENNReal.ofReal_lt_top⟩ else 0
  have hFv (u : ℂ) (hu : u ∈ ball c R) : (F u).val = U u := by simp only [F, dite_eq_left hu]
  have hF : AnalyticOnNhd ℂ F (ball c R) := by
    apply coefficientRgReferenceChart_analytic_of_coefficients Q' F c (M := max B 0)
    · intro n a x u hu
      exact (hcoeff (n + 2) a x u hu).congr
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu)
          (fun v hv => congrArg (fun K : JetKernel D.shell.p => K.value (n + 2) a x) (hFv v hv).symm))
    · intro u hu
      change ((F u).val.normAt Q'.κ Q'.ρ Q'.s).toReal ≤ _
      rw [hFv u hu]
      exact (ENNReal.toReal_le_of_le_ofReal (le_max_right B 0)
        ((hnorm u hu).trans (ENNReal.ofReal_le_ofReal (le_max_left B 0))))
  obtain ⟨_, T, _, hT, _⟩ := jetPropagatorMark_readout_clm (p := D.shell.p) Q' hκ C.rho_ge_one
  let ζ (u : ℂ) := (H u).normalization j
  intro u hu
  have hz₀ : ζ u ≠ 0 := by
    intro he
    have hb := (hζ' u hu j le_rfl).2
    change ‖ζ u - 1‖ < 1 / 96 at hb
    rw [he] at hb
    norm_num at hb
  have h := (jetFlowLocalNormalize_analyticAt (T (F u)) (ζ u) hz₀).comp
    (f := fun v => (T (F v), ζ v))
    (((T.analyticAt (F u)).comp (hF u hu)).prod (hζ' u hu j le_rfl).1)
  apply h.congr
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  change jetFlowLocalNormalize (ζ v) (T (F v)) = _
  rw [hT (F v), hFv v hv, ← JetKernel.localReadout_normalize]
  have he : U v = (G v).integration j ((G v).flowInput D.shell (H v) V j) := by
    dsimp only [U, W, L, G]
    rw [← jetKernelTree_integration_eq_of_shell_eq (fun _ => g v j) (g v) j rfl, hIv v hv]
    rfl
  rw [he]
  congr 3
  exact (infraredScale_succ D.shell j).symm

end TiltedIsing.Impl.RG
