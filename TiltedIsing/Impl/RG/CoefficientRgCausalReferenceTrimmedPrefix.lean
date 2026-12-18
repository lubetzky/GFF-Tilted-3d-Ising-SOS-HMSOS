-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceTrimmedStep
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceCrossingChart
import TiltedIsing.Impl.RG.JetKernelFiniteHistoryMaps
import TiltedIsing.Impl.RG.JetKernelHistoryPolydiscBounds
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksFlow
import Mathlib.Tactic

/-! # The actual sampled reference prefix along scalar paths

Lemma 5.22 [`lem:reference-history-derivatives`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. Local quartic coordinates and
scalar ratios may vary together. At every absolute step the signed
prefix is analytic in the sampled irrelevant chart.
-/

public section

namespace TiltedIsing.Impl.RG

open Metric
open scoped ENNReal

private theorem referenceLocalQuartic_analyticAt
    {p : Fin 2 → ℝ × ℝ} (s : ℝ) (l : ℂ → ℂ) {u : ℂ} (ha : AnalyticAt ℂ l u)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    AnalyticAt ℂ (fun t => (JetKernel.localize p s ⟨0, 0, l t⟩).value n a x) u := by
  classical
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, Pi.zero_apply,
    mul_zero, jetLocalQuartic, JetKernel.onsite]
  apply analyticAt_const.add
  split_ifs
  · exact ha.mul analyticAt_const
  all_goals exact analyticAt_const

private theorem referencePrefixIntegration_succ
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ} (D : InfraredShellData)
    (g : ℕ → JetKernelOneStepPairingData p)
    (H : JetKernelPrescribedHistory) (Z I : JetKernel p) (k : ℕ)
    (hI : I = (jetKernelCanonicalIntegration g).irrelevantFlow D H Z k) :
    let V := (JetKernel.localize p (infraredScale D k) (H.localCoefficients k)).add I
    (((jetKernelCanonicalIntegration (fun _ => g k)).integration k V).normalize
      (H.normalization k)).trim D (k + 1) =
      (jetKernelCanonicalIntegration g).irrelevantFlow D H Z (k + 1) := by
  intro V
  rw [← jetKernelTree_integration_eq_of_shell_eq (fun _ => g k) g k rfl V]
  rw [JetKernelIntegration.irrelevantFlow_succ, JetKernelIntegration.flowOutput,
    JetKernelIntegration.flowInput]
  unfold V
  rw [hI]

set_option backward.isDefEq.respectTransparency false in
/-- The actual sampled pure reference prefix is analytic along any
scalar path of prescribed quartics and ratios in the common
small-history domain. Its quadratic norm bound holds on the entire
path, independently of the terminal shell. -/
theorem coefficientRgReferencePrefix_trimmed_analytic_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (l z : ℂ → ℕ → ℂ) (c : ℂ) (N : ℕ) (e : ℝ)
    {R : ℝ} (he : 0 ≤ e) (heC : e ≤ C.ε₀)
    (hl : ∀ u ∈ ball c R, ∀ k ≤ N, AnalyticAt ℂ (fun t => l t k) u ∧ ‖l u k‖ ≤ e)
    (hz : ∀ u ∈ ball c R, ∀ k ≤ N + 1, AnalyticAt ℂ (fun t => z t k) u ∧ ‖z u k‖ < 1 / 96)
    (hS : ∀ u ∈ ball c R, ∀ k ≤ N, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (z u) true k))
      C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let H (u : ℂ) : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, l u k⟩, fun k => 1 + z u (k + 1)⟩
    let G (u : ℂ) := jetKernelCanonicalIntegration
      (fun k => sourceRGShellPairing D (criticalComplexShells D (z u) true k))
    ∀ k ≤ N + 1, ∃ I : ℂ → JetKernelTreeFlowSpace D.shell.p C D.shell k,
      AnalyticOnNhd ℂ I (ball c R) ∧
      ∀ u ∈ ball c R,
        (I u).val = (G u).irrelevantFlow D.shell (H u) (JetKernel.zero D.shell.p) k ∧
        ‖I u‖ ≤ C.C₁ * (C.CLoc * e) ^ 2 := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro H G
  let Z := JetKernel.zero D.shell.p
  let B := C.C₁ * (C.CLoc * e) ^ 2
  let M := C.CLoc * e + B
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hC₁ : 0 ≤ C.C₁ := by
    have hd : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hcR : 0 ≤ C.cR := zero_le_one.trans (@JetFlowCalculusBounds.cR_ge_one coefficientRgReferenceSampler C bounds)
    unfold JetFlowConstants.C₁
    positivity [C.c₁_pos, C.cΓ_pos]
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hB : 0 ≤ B := by positivity
  have hM : 0 ≤ M := add_nonneg (mul_nonneg hL he) hB
  have hsmall : (C.c₁ / C.cΓ) * M ≤ 1 := by
    have hR : M ≤ C.inputRadius := by
      simpa only [M, B, mul_zero, add_zero] using
        jetFlowConstants_input_norm_radius C e 0 he heC le_rfl (by positivity [C.cS_pos]) 0
    exact (mul_le_mul_of_nonneg_left hR (div_pos C.c₁_pos C.cΓ_pos).le).trans
      (jetFlowConstants_inputRadius_small C (@JetFlowCalculusBounds.cR_ge_one coefficientRgReferenceSampler C bounds)).le
  have hloc (u : ℂ) (hu : u ∈ ball c R) (k : ℕ) (hk : k ≤ N) :
      (((H u).localCoefficients k).magnitude : ℝ) ≤ e := by
    simpa [H, JetLocalCoefficients.magnitude, Pi.zero_def, Real.norm_eq_abs] using (hl u hu k hk).2
  have hbound (u : ℂ) (hu : u ∈ ball c R) (k : ℕ) (hk : k ≤ N + 1) :
      ((G u).irrelevantFlow D.shell (H u) Z k).normAt C.κ C.ρ (infraredScale D.shell k) ≤
        ENNReal.ofReal B := by
    rw [← coefficientRgReferenceSampler_flow D (G u) (H u) Z k]
    exact @coefficientRgZeroInitialFlow_normAt_le_of_shellControl coefficientRgReferenceSampler _
      C bounds _ D.shell (H u) N e he heC (fun h hh => (hS u hu h hh).some)
      (fun h _ => coefficientRgReferenceSampler_valid D (h + 1))
      (fun h hh => by simpa [H, add_sub_cancel_left] using (hz u hu (h + 1) (by omega)).2.le)
      (fun h hh => hloc u hu h hh) k hk
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => analyticAt_const, fun u hu => ⟨?_, ?_⟩⟩
    · change Z = Z.trim D.shell 0
      exact (Z.trim_eq_zero_of_onsite_quadratic_zeroJets (fun _ _ _ _ => rfl)
        (fun _ _ _ h => absurd rfl h) D.shell 0).symm
    · simpa using hB
  | succ k ih =>
    have hkN : k ≤ N := by omega
    obtain ⟨I, hI, heI⟩ := ih (by omega)
    let Q := jetKernelTreeFlowNormParameters C D.shell k
    let V (u : ℂ) := (JetKernel.localize D.shell.p Q.s ((H u).localCoefficients k)).add (I u).val
    have hV (u : ℂ) (hu : u ∈ ball c R) : (V u).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal M := by
      have hfin : ((I u).val.normAt Q.κ Q.ρ Q.s) ≠ ⊤ := (I u).property.2.ne
      have hK : (I u).val.normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal (heI u hu).2
      have hW := (JetKernel.localize_normAt_le D.shell.p C.κ C.ρ Q.s Q.scale_pos
        ((H u).localCoefficients k)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hloc u hu k hkN) hL))
      rw [show M = C.CLoc * e + B from rfl, ENNReal.ofReal_add (mul_nonneg hL he) hB]
      exact (JetKernel.add_normAt_le _ _ Q.κ Q.ρ Q.s Q.scale_pos.le).trans (add_le_add hW hK)
    have ht (K : JetKernel D.shell.p) :
        (K.trim D.shell (k + 1)).normAt Q.κ Q.ρ (Q.s / 2) ≤
          ENNReal.ofReal C.cR * K.pretrimNorm Q.κ Q.ρ Q.s := by
      rw [← coefficientRgReferenceSampler_trim D K (k + 1)]
      simpa only [Q, jetKernelTreeFlowNormParameters, infraredScale_succ] using
        @JetFlowCalculusBounds.trim_bound coefficientRgReferenceSampler C bounds D.shell k
          (coefficientRgReferenceSampler_valid D (k + 1)) D.shell.p K
    have hgg : 4 * (Real.sqrt C.cΓ / Q.ρ) ≤ 1 / 4 :=
      C.gram_reserve.trans (by norm_num)
    obtain ⟨F, hF, hval⟩ := coefficientRgReferenceTrimmedStep_analytic_of_shellControl D k Q C.κ_pos
      (fun u => (H u).localCoefficients k) I z (fun u => (H u).normalization k) c
      C.c₁_pos C.cΓ_pos hM (zero_le_one.trans (@JetFlowCalculusBounds.cR_ge_one coefficientRgReferenceSampler C bounds)) hgg hsmall
      (fun u hu => ⟨(hz u hu k (by omega)).1, (hz u hu k (by omega)).2.trans (by norm_num)⟩)
      (fun u hu => ⟨analyticAt_const.add (hz u hu (k + 1) (by omega)).1,
        by simpa only [H, add_sub_cancel_left] using (hz u hu (k + 1) (by omega)).2⟩)
      hI (fun u hu => referenceLocalQuartic_analyticAt _ _ (hl u hu k hkN).1)
      (fun u hu => hS u hu k hkN) ht (jetF54SamplingKernel_valid D (k + 1)) hV
    let J (u : ℂ) := jetKernelNextScaleIsometry D.shell.p C D.shell k (F u)
    have heJ (u : ℂ) (hu : u ∈ ball c R) :
        (J u).val = (G u).irrelevantFlow D.shell (H u) Z (k + 1) := by
      change (jetKernelNextScaleValue D.shell.p C D.shell k (F u)).val = _
      rw [jetKernelNextScaleValue_val, hval u hu]
      exact referencePrefixIntegration_succ D.shell
        (fun i => sourceRGShellPairing D (criticalComplexShells D (z u) true i))
        (H u) Z (I u).val k (heI u hu).1
    refine ⟨J, fun u hu => ((jetKernelNextScaleIsometry D.shell.p C D.shell k).toContinuousLinearMap.analyticAt _).comp
      (hF u hu), fun u hu => ⟨heJ u hu, ?_⟩⟩
    change ((J u).val.normAt C.κ C.ρ (infraredScale D.shell (k + 1))).toReal ≤ B
    rw [heJ u hu]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound u hu (k + 1) hk)).trans_eq
      (ENNReal.toReal_ofReal hB)

end TiltedIsing.Impl.RG
