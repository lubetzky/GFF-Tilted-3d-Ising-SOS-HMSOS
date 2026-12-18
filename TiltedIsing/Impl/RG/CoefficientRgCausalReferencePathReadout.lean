-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRestart
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceTerminalMarks
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceIntegrationChart
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import TiltedIsing.Impl.RG.JetKernelHistoryPolydiscBounds
import Mathlib.Tactic

/-! # Analyticity of the prescribed readouts along complex paths

Lemma 5.22 [`lem:reference-history-derivatives`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. The two readouts may vary in all
quartic and scalar coordinates along the same complex path. The
prefix and terminal integration use their exact signed kernels.
-/

public section

namespace TiltedIsing.Impl.RG

open Metric
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The actual scalar and normalized beta are analytic along each
analytic complex path of prescribed histories satisfying common
smallness and shell control. The activity threshold is uniform in
the chart, terminal shell and path. -/
theorem coefficientRgPrescribedReferencePath_analytic_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ (D : AdaptedInfraredCutoffData) (l z : ℂ → ℕ → ℂ)
      (c : ℂ) (j : ℕ) (e R : ℝ), 0 ≤ e → e ≤ e₀ →
      m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
      (∀ u ∈ ball c R, ∀ k ≤ j, AnalyticAt ℂ (fun t => l t k) u ∧ ‖l u k‖ ≤ e) →
      (∀ u ∈ ball c R, ∀ k ≤ j + 1, AnalyticAt ℂ (fun t => z t k) u ∧ ‖z u k‖ < 1 / 96) →
      (∀ u ∈ ball c R, ∀ k ≤ j, Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D (z u) true k))
        C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) →
      AnalyticOnNhd ℂ (fun u => criticalComplexPrescribedScalar D (l u) (z u) j) (ball c R) ∧
      AnalyticOnNhd ℂ (fun u => criticalComplexPrescribedReferenceBeta D (l u) (z u) j) (ball c R) := by
  obtain ⟨r, _, hr, _, hread⟩ := coefficientRgPrescribedReferenceBeta_le_of_shellControl C bounds hm
  refine ⟨min r C.ε₀, lt_min hr C.epsilon_pos, ?_⟩
  intro D l z c j e R he he₀ hlin hl hz hS
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let H (u : ℂ) : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, l u k⟩, fun k => 1 + z u (k + 1)⟩
  let g (u : ℂ) (i : ℕ) := sourceRGShellPairing D (criticalComplexShells D (z u) true i)
  let G (u : ℂ) := jetKernelCanonicalIntegration (g u)
  let Z := JetKernel.zero D.shell.p
  let s := infraredScale D.shell j
  let B := C.C₁ * (C.CLoc * e) ^ 2
  let M := C.CLoc * e + B
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have heC := he₀.trans (min_le_right _ _)
  have hcR := @JetFlowCalculusBounds.cR_ge_one coefficientRgReferenceSampler C bounds
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hB : 0 ≤ B := by
    have hdecay : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hcR₀ : 0 ≤ C.cR := zero_le_one.trans hcR
    unfold B JetFlowConstants.C₁
    positivity [C.c₁_pos, C.cΓ_pos]
  have hM : 0 ≤ M := add_nonneg (mul_nonneg hL he) hB
  have hsmall : (C.c₁ / C.cΓ) * M ≤ 1 := by
    have h := jetFlowConstants_input_norm_radius C e 0 he heC le_rfl (by positivity [C.cS_pos]) 0
    have hMR : M ≤ C.inputRadius := by simpa only [M, B, mul_zero, add_zero] using h
    exact (mul_le_mul_of_nonneg_left hMR (div_pos C.c₁_pos C.cΓ_pos).le).trans
      (jetFlowConstants_inputRadius_small C hcR).le
  have hreserve : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    have h := jetSharp_normalization_reserve 1 (by norm_num)
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div] at h
    linarith [C.gram_reserve]
  obtain ⟨I, hI, hIV⟩ := coefficientRgReferencePrefix_trimmed_analytic_of_shellControl
    C bounds D l z c j e he heC hl hz hS j (Nat.le_succ _)
  let V (u : ℂ) := (JetKernel.localize D.shell.p s ((H u).localCoefficients j)).add (I u).val
  have hcoeff (u : ℂ) (hu : u ∈ ball c R) (n : ℕ)
      (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      AnalyticAt ℂ (fun t => (V t).value n a x) u := by
    let Q := jetKernelTreeFlowNormParameters C D.shell j
    have hloc : AnalyticAt ℂ
        (fun t => (JetKernel.localize D.shell.p s ⟨0, 0, l t j⟩).value n a x) u := by
      classical
      simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, Pi.zero_apply,
        mul_zero, jetLocalQuartic, JetKernel.onsite]
      apply analyticAt_const.add
      split_ifs
      · exact (hl u hu j le_rfl).1.mul analyticAt_const
      all_goals exact analyticAt_const
    apply hloc.add
    rcases n with _ | _ | n
    · have hzero (t : ℂ) : (I t).val.value 0 a x = 0 := (I t).val.support 0 a (by omega) x
      rw [funext hzero]
      exact analyticAt_const
    · have hzero (t : ℂ) : (I t).val.value 1 a x = 0 := (I t).val.support 1 a (by omega) x
      rw [funext hzero]
      exact analyticAt_const
    · exact ((jetKernelChartEvaluation Q n a x).analyticAt (I u)).comp (hI u hu)
  have hV (u : ℂ) (hu : u ∈ ball c R) : (V u).normAt C.κ C.ρ s ≤ ENNReal.ofReal M := by
    have hfin : ((I u).val.normAt C.κ C.ρ s) ≠ ⊤ := (I u).property.2.ne
    have hK : (I u).val.normAt C.κ C.ρ s ≤ ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (hIV u hu).2
    have hH : (((H u).localCoefficients j).magnitude : ℝ) ≤ e := by
      simpa [H, JetLocalCoefficients.magnitude, Pi.zero_def, Real.norm_eq_abs] using
        (hl u hu j le_rfl).2
    rw [show M = C.CLoc * e + B from rfl, ENNReal.ofReal_add (mul_nonneg hL he) hB]
    exact (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans (add_le_add
      ((JetKernel.localize_normAt_le D.shell.p C.κ C.ρ s hs _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hH hL))) hK)
  obtain ⟨F, hF, hval⟩ := coefficientRgReferenceIntegration_chart_analytic_of_shellControl D j V z c
    C.κ_pos.le hρ hs C.c₁_pos C.cΓ_pos hM hreserve hsmall
    (fun u hu => ⟨(hz u hu j (Nat.le_succ _)).1, (hz u hu j (Nat.le_succ _)).2.trans (by norm_num)⟩)
    hcoeff hV (fun u hu => hS u hu j le_rfl)
  let Q : JetKernelTreeNormParameters := ⟨C.κ, C.ρ, s / 2, hρ, half_pos hs⟩
  obtain ⟨_, L, _, heL, _⟩ := jetPropagatorMark_readout_clm (p := D.shell.p) Q C.κ_pos C.rho_ge_one
  let scalar (u : ℂ) := criticalComplexPrescribedScalar D (l u) (z u) j
  let quartic (u : ℂ) := criticalComplexPrescribedQuartic D (l u) (z u) j
  have hU (u : ℂ) (hu : u ∈ ball c R) : (F u).val =
      criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory (l u)) Z (z u) true j := by
    rw [hval u hu, coefficientRgReferenceUnrescaled_eq_flowInput]
    change (jetKernelCanonicalIntegration (fun _ => g u j)).integration j (V u) =
      (G u).integration j ((G u).flowInput D.shell (H u) Z j)
    calc
      _ = (G u).integration j (V u) :=
        canonicalIntegration_congr_step (g := fun _ => g u j) (g' := g u) j rfl (V u)
      _ = _ := by
        apply congrArg ((G u).integration j)
        change (JetKernel.localize D.shell.p s ((H u).localCoefficients j)).add (I u).val =
          (JetKernel.localize D.shell.p s ((H u).localCoefficients j)).add
            ((G u).irrelevantFlow D.shell (H u) Z j)
        exact congrArg ((JetKernel.localize D.shell.p s ((H u).localCoefficients j)).add)
          (hIV u hu).1
  have heq (u : ℂ) (hu : u ∈ ball c R) :
      (L (F u)).2.1 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0) = scalar u ∧
      (L (F u)).2.2 = quartic u := by
    rw [heL, hU u hu, show Q.s = infraredScale D.shell (j + 1) from (infraredScale_succ _ _).symm]
    exact ⟨rfl, rfl⟩
  have hSnd (u : ℂ) (hu : u ∈ ball c R) :
      AnalyticAt ℂ (fun t => (L (F t)).2) u :=
    analyticAt_snd.comp ((L.analyticAt _).comp (hF u hu))
  have hSc : AnalyticOnNhd ℂ scalar (ball c R) := by
    intro u hu
    have hfirst : AnalyticAt ℂ (fun t => (L (F t)).2.1) u :=
      analyticAt_fst.comp (hSnd u hu)
    have hj := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hfirst (0 : Fin 2)) (0 : Fin 2)
    have hquot : AnalyticAt ℂ (fun t => (L (F t)).2.1 0 0 /
        linearDispersion D.shell 0 (jetMomentumBasis 0)) u := by
      simp only [div_eq_mul_inv]
      exact hj.mul analyticAt_const
    exact hquot.congr (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu)
      (fun t ht => (heq t ht).1))
  refine ⟨hSc, fun u hu => ?_⟩
  have hQa : AnalyticAt ℂ quartic u := (analyticAt_snd.comp (hSnd u hu)).congr
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) (fun t ht => (heq t ht).2))
  have hb := (hread D (l u) (z u) j e he (he₀.trans (min_le_left _ _)) hlin
    (fun k hk => (hl u hu k hk).2) (fun k hk => (hz u hu k (hk.trans (Nat.le_succ _))).2.le) (hS u hu)).1.2
  have hden : 1 + scalar u ≠ 0 := by
    intro h
    have hzero : scalar u = -1 := eq_neg_of_add_eq_zero_right h
    change ‖scalar u‖ ≤ 1 / 2 at hb
    rw [hzero, norm_neg, norm_one] at hb
    norm_num at hb
  change AnalyticAt ℂ (fun t => quartic t / (1 + scalar t) ^ 2 - l t j) u
  exact ((hQa.div ((analyticAt_const.add (hSc u hu)).pow 2) (pow_ne_zero _ hden)).sub
    (hl u hu j le_rfl).1)

end TiltedIsing.Impl.RG
