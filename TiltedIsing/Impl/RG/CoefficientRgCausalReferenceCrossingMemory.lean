-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceCrossingChart
public import TiltedIsing.Impl.RG.CoefficientRgCurvatureSampledSuffix
public import TiltedIsing.Impl.RG.JetKernelMemoryConstant
import TiltedIsing.Impl.RG.JetKernelPropositionTwoCanonical
import Mathlib.Tactic

/-! # Short memory of a normalization crossing with the propagators held fixed

The sampled suffix uses the same kernel as the absolute prefix.
Its constants can therefore be used directly after a
restart (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]).
-/

public section

open Metric
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Change the initial dyadic scale without changing the adapted
coordinates or the dispersion. -/
private noncomputable def shiftedAdaptation (D : AdaptedInfraredCutoffData) (k : ℕ) :
    AdaptedInfraredCutoffData :=
  { D with
    shell := jetPropagatorMarkShiftShell D.shell k
    adapted_chart_margin := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell k) (by norm_num))
      (norm_nonneg _)).trans_lt D.adapted_chart_margin
    adapted_separation_margin := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell k) (by norm_num))
      (norm_nonneg _)).trans_lt D.adapted_separation_margin }

/-- The calculus sampler and the sampler agree on the shifted chart.
Both sample at the same absolute dyadic scale. -/
theorem coefficientRgReferenceSampler_shift_kernel (D : AdaptedInfraredCutoffData)
    (k n : ℕ) :
    coefficientRgReferenceSampler.kernel (jetPropagatorMarkShiftShell D.shell k) n =
      (jetF54SamplingKernel D).kernel D.shell (k + n) := by
  rw [← jetF54SamplingKernel_shift D D.shell k n]
  exact coefficientRgReferenceSampler_kernel (shiftedAdaptation D k) n

/-- The shifted beta is the absolute beta. In particular
the signed remainder is the same at every step after the restart. -/
theorem coefficientRgReferenceSampler_suffixBeta_eq
    (D : AdaptedInfraredCutoffData) (g : ℕ → JetKernelOneStepPairingData D.shell.p)
    (H : JetKernelPrescribedHistory) (I : JetKernel D.shell.p) (k n : ℕ) :
    let G := jetKernelCanonicalIntegration g
    let E := jetPropagatorMarkShiftShell D.shell k
    let V := (JetKernel.localize D.shell.p (infraredScale D.shell (k + n))
      (H.localCoefficients (k + n))).add
      (@jetFlowSampledSuffix (jetF54SamplingKernel D) _ G D.shell H k I n)
    let ζ := H.normalization (k + n)
    @jetFlowBetaFromWithSampling coefficientRgReferenceSampler _
      (jetKernelCanonicalIntegration (fun i => g (k + i))) E
      (jetPropagatorMarkShiftHistory H k) I n =
      (((G.integration (k + n) V).normalize ζ).add ((V.normalize ζ).smul (-1))).localReadout
        (infraredScale D.shell (k + n + 1)) := by
  intro G E V ζ
  let R := jetKernelCanonicalIntegration (fun i => g (k + i))
  let P := jetPropagatorMarkShiftHistory H k
  have htrim (K : JetKernel D.shell.p) (h : ℕ) :
      @JetKernel.trim coefficientRgReferenceSampler _ K E h =
        @JetKernel.trim (jetF54SamplingKernel D) _ K D.shell (k + h) :=
    (@jetPropagatorMarkShiftShell_trim_of_kernel coefficientRgReferenceSampler _ K D.shell k h
      ((coefficientRgReferenceSampler_shift_kernel D k h).trans
        (coefficientRgReferenceSampler_kernel D (k + h)).symm)).trans
      (coefficientRgReferenceSampler_trim D K (k + h))
  have hflow (h : ℕ) :
      @jetFlowFromWithSampling coefficientRgReferenceSampler _ R E P I h =
        @jetFlowSampledSuffix (jetF54SamplingKernel D) _ G D.shell H k I h := by
    induction h with
    | zero => rfl
    | succ h ih =>
      simp only [jetFlowFromWithSampling, jetFlowSampledSuffix]
      rw [ih, htrim]
      simp only [E,
        jetPropagatorMarkShiftShell_scale, P, jetPropagatorMarkShiftHistory, R,
        jetPropagatorMarkShift_integration, Nat.add_succ]
      any_goals rfl
  change @jetFlowBetaFromWithSampling coefficientRgReferenceSampler _ R E P I n = _
  unfold jetFlowBetaFromWithSampling V ζ
  rw [hflow n]
  simp only [E, jetPropagatorMarkShiftShell_scale, P,
    jetPropagatorMarkShiftHistory, R, jetPropagatorMarkShift_integration, Nat.add_succ]
  any_goals rfl

/-- At a restarted chart, the exact sampled estimate applies to the
normalization-crossing path. Its geometric factor is uniform in the
length of the suffix, and its seed norm is quadratic in the activity.
Here the propagators of the suffix are held fixed, so this is the
crossing contribution to the mark in the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. -/
theorem coefficientRgReferenceCrossing_suffixMark_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (k : ℕ) {e : ℝ}
    (he : 0 ≤ e) (heC : e ≤ C.ε₀)
    (hl : ∀ h ≤ k, ‖l h‖ ≤ e) (hz : ∀ h ≤ k, ‖z h‖ ≤ 1 / 96)
    (S : ∀ h, h ≤ k → Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true h))
      C.κ (infraredScale D.shell h) C.c₁ C.cΓ))
    (t : ℂ) (ht : ‖t‖ ≤ 1 / 192)
    (hsmall : C.C₁ * (C.CLoc * e) ^ 2 ≤ 3 * C.cS * C.ε₀)
    (g : ℕ → JetKernelOneStepPairingData D.shell.p) (H : JetKernelPrescribedHistory) (n : ℕ)
    (hlocal : ∀ h, h ≤ n → ((H.localCoefficients (k + 1 + h)).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ n → ‖H.normalization (k + 1 + h) - 1‖ ≤ C.ε₀) :
    let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true k
    let G := jetKernelCanonicalIntegration g
    let j := k + 1 + n
    (∀ h, h ≤ n → Nonempty (JetKernelTreeShellControl (g (k + 1 + h))
      C.κ (infraredScale D.shell (k + 1 + h)) C.c₁ C.cΓ)) →
    ∃ v : JetFlowLocalVector, HasDerivAt (fun u =>
      letI : JetSamplingKernel := jetF54SamplingKernel D
      let I := (U.normalize (1 + u)).trim D.shell (k + 1)
      let V := (JetKernel.localize D.shell.p (infraredScale D.shell j)
        (H.localCoefficients j)).add (jetFlowSampledSuffix G D.shell H (k + 1) I n)
      let ζ := H.normalization j
      jetFlowLocalEncode
        ((((G.integration j V).normalize ζ).add ((V.normalize ζ).smul (-1))).localReadout
          (infraredScale D.shell (j + 1)))) v t ∧
      ‖v‖ ≤ C.calculusMemoryConstant * jetFlowDecay ^ n * (384 * (C.C₁ * (C.CLoc * e) ^ 2)) := by
  classical
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  intro U G j T
  obtain ⟨F, hF, hval, hmark⟩ :=
    coefficientRgReferenceCrossing_analytic_quadratic_of_shellControl C bounds D l z k e he heC hl hz S
  let E := jetPropagatorMarkShiftShell D.shell (k + 1)
  let r h := g (k + 1 + h)
  let P := jetPropagatorMarkShiftHistory H (k + 1)
  let Q := jetKernelTreeFlowNormParameters C D.shell (k + 1)
  let R := jetKernelTreeFlowNormParameters C E 0
  have hs : infraredScale E 0 = infraredScale D.shell (k + 1) := by
    rw [jetPropagatorMarkShiftShell_scale, Nat.add_zero]
  have hQR : Q = R := by
    let s : {x : ℝ // 0 < x} := ⟨infraredScale D.shell (k + 1),
      div_pos D.shell.dStar.property (by positivity)⟩
    let s' : {x : ℝ // 0 < x} := ⟨infraredScale E 0, div_pos E.dStar.property (by positivity)⟩
    have hss : s = s' := Subtype.ext hs.symm
    exact congrArg (fun s : {x : ℝ // 0 < x} =>
      (⟨C.κ, C.ρ, s.val, zero_lt_one.trans_le C.rho_ge_one, s.property⟩ :
        JetKernelTreeNormParameters)) hss
  let iso := jetKernelParameterIsometry D.shell.p Q R hQR
  let I (u : ℂ) : JetKernelTreeFlowSpace D.shell.p C E 0 := iso (F u)
  have ht' : t ∈ ball (0 : ℂ) (1 / 96) :=
    mem_ball_zero_iff.mpr (ht.trans_lt (by norm_num))
  have hI : HasDerivAt I (iso (deriv F t)) t :=
    iso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hF t ht').differentiableAt.hasDerivAt
  have hδ : 0 ≤ C.ε₀ := C.epsilon_pos.le
  have hIδ : ‖I t‖ ≤ 3 * C.cS * C.ε₀ := by
    rw [show ‖I t‖ = ‖F t‖ from iso.norm_map _]
    exact ((hval t (mem_ball_zero_iff.mp ht')).2).trans hsmall
  have S' (h : ℕ) (hh : h ≤ n) :
      Nonempty (JetKernelTreeShellControl (r h) C.κ (infraredScale E h) C.c₁ C.cΓ) := by
    simpa only [E, jetPropagatorMarkShiftShell_scale, r] using T h hh
  have hd (h : ℕ) (_hh : h ≤ n) : JetSamplingKernel.Valid E (h + 1) :=
    coefficientRgReferenceSampler_valid (shiftedAdaptation D (k + 1)) (h + 1)
  have hr (K : JetKernel D.shell.p) (hK : K.FiniteAt C.κ C.ρ (infraredScale E n / 2)) :=
    bounds.readout_bound D.shell.p K _ (half_pos (div_pos E.dStar.property (by positivity))) hK
  obtain ⟨hC, hβ, hβδ, hself, hsecond⟩ := jetFlowConstants_calculusMemoryConstant_bounds C
  have hP := jetFlow_propositionTwo_canonical_of_initial_bound C bounds r E P n
    (fun h hh => (S' h hh).some) hd
    (fun h hh => bounds.trim_bound E h (hd h hh) D.shell.p) hr
    C.calculusMemoryConstant hβ hβδ hself hsecond (I t).val (I t)
    ((I t).property.1.trim_eq E 0).symm C.ε₀ hδ le_rfl hIδ
    (fun h hh => hlocal h hh) (fun h hh => hζ h hh)
  obtain ⟨v, hv, hb⟩ := coefficientRgSampledSuffixBeta_hasDerivAt_of_proposition2 C
    C.calculusMemoryConstant r E P n C.ε₀ I (iso (deriv F t)) t hI hP
  refine ⟨v, hv.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [ball_mem_nhds t (sub_pos.mpr (mem_ball_zero_iff.mp ht'))] with u hu
    have hu' : ‖u‖ < 1 / 96 := by
      have hud : ‖u - t‖ < 1 / 96 - ‖t‖ := by simpa [mem_ball, dist_eq_norm] using hu
      have hun := norm_add_le (u - t) t
      rw [sub_add_cancel] at hun
      linarith
    have heq : (I u).val = @JetKernel.trim (jetF54SamplingKernel D) _
        (U.normalize (1 + u)) D.shell (k + 1) :=
      (jetKernelParameterIsometry_val _ _ _ _ _).trans (hval u hu').1
    change _ = jetFlowLocalEncode (jetFlowBetaFromWithSampling
      (jetKernelCanonicalIntegration r) E P (I u).val n)
    rw [heq, coefficientRgReferenceSampler_suffixBeta_eq D g H _ (k + 1) n]
  · rw [iso.norm_map] at hb
    have hdecay : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    exact hb.trans (mul_le_mul_of_nonneg_left (hmark t ht)
      (mul_nonneg hC.le (pow_nonneg hdecay n)))

end TiltedIsing.Impl.RG
