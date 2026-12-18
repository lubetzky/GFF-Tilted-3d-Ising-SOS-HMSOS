-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceCrossingBound
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.JetKernelHistoryPolydiscBounds
import Mathlib.Tactic

/-! # The sampled chart for a reference normalization crossing

The quartic activities and the scalar ratios have independent radii.
This allows the last outgoing ratio to reach the boundary normalization
used to construct the analytic degree multiplier (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]).
-/

public section

open Set Metric
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem zero_trim [JetSamplingKernel] (p : Fin 2 → ℝ × ℝ)
    (D : InfraredShellData) :
    (JetKernel.zero p).trim D 0 = JetKernel.zero p :=
  (JetKernel.zero p).trim_eq_zero_of_onsite_quadratic_zeroJets (fun _ _ _ _ => rfl)
    (fun _ _ _ h => absurd rfl h) D 0

/-- On a zero-initial prefix the irrelevant kernel has a quadratic
bound in the local activities, even when the scalar ratios range in
the fixed disc of radius `1 / 96`. The trimming estimate is the one for
the same calculus record used in the sampled suffix. -/
theorem coefficientRgZeroInitialFlow_normAt_le_of_shellControl
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (j : ℕ) (e : ℝ)
    (he : 0 ≤ e) (heC : e ≤ C.ε₀)
    (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
    (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ 1 / 96)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ e) :
    ∀ h, h ≤ j + 1 →
      ((jetKernelCanonicalIntegration g).irrelevantFlow D H (JetKernel.zero p) h).normAt
        C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal (C.C₁ * (C.CLoc * e) ^ 2) := by
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hcR : 0 ≤ C.cR := zero_le_one.trans bounds.cR_ge_one
  have hratio : 0 ≤ C.c₁ / C.cΓ := (div_pos C.c₁_pos C.cΓ_pos).le
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hq1 : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  let M := C.C₁ * (C.CLoc * e) ^ 2
  have hM : 4 * C.cR * (C.c₁ / C.cΓ) * (C.CLoc * e) ^ 2 / (1 - jetFlowDecay) = M := by
    simp only [M, JetFlowConstants.C₁, div_mul_eq_mul_div]
  have hR : C.CLoc * e + M ≤ C.inputRadius := by
    simpa only [M, mul_zero, add_zero] using
      jetFlowConstants_input_norm_radius C e 0 he heC le_rfl (by positivity [C.cS_pos]) 0
  have hsmall := jetFlowConstants_derivative_rate_le C M
    ((le_add_of_nonneg_left (mul_nonneg hL he)).trans hR)
  have hbranch := (mul_le_mul_of_nonneg_left hR hratio).trans
    (jetFlowConstants_inputRadius_small C bounds.cR_ge_one).le
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hz := jetKernelOneStep_le_self_constant 0
    norm_num at hz
    linarith
  have hb := jetCanonicalIrrelevant_bound_through_of_sharp_step g D H (JetKernel.zero p) j
    C.κ C.ρ ((2 : ℝ) ^ (-(15 / 16 : ℝ))) C.cR jetKernelOneStepSelfConstant
    (Real.sqrt C.cΓ / C.ρ) (C.c₁ / C.cΓ) (C.CLoc * e) 0 jetFlowDecay hcR hratio
    (mul_nonneg hL he) le_rfl hq hq1
    (by
      rw [hM, zero_add]
      unfold jetKernelSelfConstant at hsmall
      nlinarith only [hsmall])
    (by simpa only [hM, add_zero] using hbranch)
    (by rw [JetKernelIntegration.irrelevantFlow, zero_trim, JetKernel.zero_normAt, ENNReal.ofReal_zero])
    (by
      intro h hh
      exact (JetKernel.localize_normAt_le p C.κ C.ρ _
        (div_pos D.dStar.property (by positivity)) _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hlocal h hh) hL)))
    (by
      intro h hh i x hi hx hI hV hB
      have hreserve : (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
          4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
        have hz := jetSharp_normalization_reserve _ (hζ h hh)
        linarith [C.gram_reserve]
      exact jetCanonicalIrrelevant_step_of_oneStepNormEstimate g D H (JetKernel.zero p) h
        C.κ C.ρ C.c₁ C.cΓ jetKernelOneStepSelfConstant (1 / 96) C.cR i x C.κ_pos hρ
        hcR hCs hi hx hratio (hd h hh) le_rfl (hζ h hh) hreserve
        ((S h hh).oneStepEstimate C.ρ (1 / 96) (H.normalization h) hρ le_rfl)
        (bounds.trim_bound D h (hd h hh) p) hI hV hB)
  intro h hh
  simpa only [hM, mul_zero, zero_add] using hb h hh

/-- The outgoing ratio mark of the actual pure complex reference flow
has the quadratic activity factor on a fixed disc, uniformly in the
chart and the marked shell. Its kernel values use sampling.
This is the first operation in the two-shell restart of the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. -/
theorem coefficientRgReferenceCrossing_analytic_quadratic_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) (e : ℝ)
    (he : 0 ≤ e) (heC : e ≤ C.ε₀)
    (hl : ∀ h ≤ j, ‖l h‖ ≤ e) (hz : ∀ h ≤ j, ‖z h‖ ≤ 1 / 96)
    (S : ∀ h, h ≤ j → Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true h))
      C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) :
    let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true j
    let Q := jetKernelTreeFlowNormParameters C D.shell (j + 1)
    let M := C.C₁ * (C.CLoc * e) ^ 2
    ∃ F : ℂ → JetKernelTreeFiniteSpace D.shell.p Q,
      AnalyticOnNhd ℂ F (ball (0 : ℂ) (1 / 96)) ∧
      (∀ t : ℂ, ‖t‖ < 1 / 96 →
        (F t).val = @JetKernel.trim (jetF54SamplingKernel D) _
          (U.normalize (1 + t)) D.shell (j + 1) ∧ ‖F t‖ ≤ M) ∧
      ∀ t : ℂ, ‖t‖ ≤ 1 / 192 → ‖deriv F t‖ ≤ 384 * M := by
  classical
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  intro U Q M
  let g h := sourceRGShellPairing D (criticalComplexShells D z true h)
  let H : JetKernelPrescribedHistory :=
    ⟨fun h => ⟨0, 0, l h⟩, fun h => if h < j then 1 + z (h + 1) else jetNormalizationReference⟩
  let G := jetKernelCanonicalIntegration g
  have hζ (h : ℕ) (hh : h ≤ j) : ‖H.normalization h - 1‖ ≤ 1 / 96 := by
    by_cases ht : h < j
    · simpa [H, ht] using hz (h + 1) (Nat.succ_le_of_lt ht)
    · simpa only [H, ite_eq_right ht] using jetNormalizationReference_distance
  have hlocal (h : ℕ) (hh : h ≤ j) : ((H.localCoefficients h).magnitude : ℝ) ≤ e := by
    simpa [H, JetLocalCoefficients.magnitude, Pi.zero_def, Real.norm_eq_abs] using hl h hh
  have hU : U = G.integration j (G.flowInput D.shell H (JetKernel.zero D.shell.p) j) := by
    let H₀ : JetKernelPrescribedHistory :=
      ⟨H.localCoefficients, fun h => if h < j then 1 + z (h + 1) else 1⟩
    have hb := coefficientRgReferenceSampler_flow D G H₀ (JetKernel.zero D.shell.p) j
    have hp : G.irrelevantFlow D.shell H₀ (JetKernel.zero D.shell.p) j =
        G.irrelevantFlow D.shell H (JetKernel.zero D.shell.p) j :=
      canonicalIrrelevantFlow_congr_prefix D.shell (JetKernel.zero D.shell.p) j
        (fun _ _ => rfl) (fun _ _ => rfl) (fun h hh => by simp [H₀, H, hh])
    have hL : (fun h => (⟨fun w => ((criticalComplexPureHistory l).q h).1 w / 2,
        ((criticalComplexPureHistory l).q h).2, (criticalComplexPureHistory l).lambda h⟩ :
        JetLocalCoefficients)) = H₀.localCoefficients := by
      funext h
      simp [H₀, H, criticalComplexPureHistory, Pi.zero_def]
    unfold U criticalComplexCanonicalUnrescaled JetKernelIntegration.flowInput
    rw [hL]
    exact congrArg (fun K => G.integration j
      ((JetKernel.localize D.shell.p (infraredScale D.shell j) (H.localCoefficients j)).add K))
      (hb.symm.trans hp)
  have hb := coefficientRgZeroInitialFlow_normAt_le_of_shellControl C bounds g D.shell H j e
    he heC (fun h hh => (S h hh).some) (fun h _ => coefficientRgReferenceSampler_valid D (h + 1))
    hζ hlocal (j + 1) le_rfl
  have hbound : ((U.normalize jetNormalizationReference).trim D.shell (j + 1)).normAt
      Q.κ Q.ρ Q.s ≤ ENNReal.ofReal M := by
    rw [hU]
    simpa only [Q, M, jetKernelTreeFlowNormParameters, G, JetKernelIntegration.irrelevantFlow_succ,
      JetKernelIntegration.flowOutput, H, lt_irrefl, ite_false] using hb
  let K : JetKernelTreeFiniteSpace D.shell.p Q :=
    ⟨(U.normalize jetNormalizationReference).trim D.shell (j + 1),
      JetKernel.trim_isIrrelevant _ _ _, hbound.trans_lt ENNReal.ofReal_lt_top⟩
  have hK : ‖K‖ ≤ M := ENNReal.toReal_le_of_le_ofReal (by
    dsimp [M]
    unfold JetFlowConstants.C₁
    have hq : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hcR : 0 ≤ C.cR := zero_le_one.trans bounds.cR_ge_one
    positivity [C.c₁_pos, C.cΓ_pos]) hbound
  let F (t : ℂ) := jetKernelDegreeOperator D.shell.p Q (jetNormalizationReference / (1 + t)) K
  obtain ⟨ha, hv, hd⟩ :=
    coefficientRgReferenceCrossing_analytic_bound_of_trim Q D.shell (j + 1) U K rfl
  refine ⟨F, ha, ?_, fun t ht => (hd t ht).trans (by gcongr)⟩
  intro t ht
  exact ⟨(hv t ht).1.trans (coefficientRgReferenceSampler_trim D _ (j + 1)), (hv t ht).2.trans hK⟩

end TiltedIsing.Impl.RG
