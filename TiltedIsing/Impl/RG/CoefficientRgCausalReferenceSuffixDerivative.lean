-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceCrossingMemory
import TiltedIsing.Impl.RG.JetKernelPropositionTwoCanonical
import Mathlib.Tactic

/-! # Sampled suffix derivative from an actual restart

The derivative estimate for the ordinary sampled suffix applies to
any small analytic seed in the absolute chart (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped ENNReal Topology

/-- Propagate a tangent of a trimmed seed at an arbitrary restart scale
through the actual sampled suffix. Its linear readout derivative has
the decay over the remaining shells. -/
theorem coefficientRgReferenceSuffix_hasDerivAt_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (g : ℕ → JetKernelOneStepPairingData D.shell.p)
    (H : JetKernelPrescribedHistory) (k n : ℕ)
    (I : ℂ → JetKernelTreeFlowSpace D.shell.p C D.shell k)
    (dI : JetKernelTreeFlowSpace D.shell.p C D.shell k) (t : ℂ)
    (hI : HasDerivAt I dI t) (hsmall : ‖I t‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h ≤ n, ((H.localCoefficients (k + h)).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h ≤ n, ‖H.normalization (k + h) - 1‖ ≤ C.ε₀)
    (hS : ∀ h ≤ n, Nonempty (JetKernelTreeShellControl (g (k + h))
      C.κ (infraredScale D.shell (k + h)) C.c₁ C.cΓ)) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let G := jetKernelCanonicalIntegration g
    let j := k + n
    let V (u : ℂ) := (JetKernel.localize D.shell.p (infraredScale D.shell j)
      (H.localCoefficients j)).add (jetFlowSampledSuffix G D.shell H k (I u).val n)
    ∃ v : JetFlowLocalVector,
      HasDerivAt (fun u => jetFlowLocalEncode
        ((G.betaKernel j (H.normalization j) (V u)).localReadout (infraredScale D.shell (j + 1))))
        v t ∧ ‖v‖ ≤ C.calculusMemoryConstant * jetFlowDecay ^ n * ‖dI‖ := by
  classical
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  intro G j V
  let E := jetPropagatorMarkShiftShell D.shell k
  let E' : AdaptedInfraredCutoffData :=
    { D with
      shell := E
      adapted_chart_margin := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell k) (by norm_num))
        (norm_nonneg _)).trans_lt D.adapted_chart_margin
      adapted_separation_margin := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell k) (by norm_num))
        (norm_nonneg _)).trans_lt D.adapted_separation_margin }
  let r h := g (k + h)
  let P := jetPropagatorMarkShiftHistory H k
  let Q := jetKernelTreeFlowNormParameters C D.shell k
  let R := jetKernelTreeFlowNormParameters C E 0
  have hQR : Q = R := by
    simp only [Q, R, jetKernelTreeFlowNormParameters, E, jetPropagatorMarkShiftShell_scale,
      Nat.add_zero]
  let L := jetKernelParameterIsometry D.shell.p Q R hQR
  let F (u : ℂ) : JetKernelTreeFlowSpace D.shell.p C E 0 := L (I u)
  have hF : HasDerivAt F (L dI) t :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hI
  have S (h : ℕ) (hh : h ≤ n) :
      Nonempty (JetKernelTreeShellControl (r h) C.κ (infraredScale E h) C.c₁ C.cΓ) := by
    simpa only [E, jetPropagatorMarkShiftShell_scale, r] using hS h hh
  have hd (h : ℕ) (_hh : h ≤ n) : JetSamplingKernel.Valid E (h + 1) :=
    coefficientRgReferenceSampler_valid E' (h + 1)
  have hr (K : JetKernel D.shell.p) (hK : K.FiniteAt C.κ C.ρ (infraredScale E n / 2)) :=
    bounds.readout_bound D.shell.p K _ (half_pos (div_pos E.dStar.property (by positivity))) hK
  obtain ⟨_, hβ, hβδ, hself, hsecond⟩ := jetFlowConstants_calculusMemoryConstant_bounds C
  have hP := jetFlow_propositionTwo_canonical_of_initial_bound C bounds r E P n
    (fun h hh => (S h hh).some) hd
    (fun h hh => bounds.trim_bound E h (hd h hh) D.shell.p) hr
    C.calculusMemoryConstant hβ hβδ hself hsecond (F t).val (F t)
    ((F t).property.1.trim_eq E 0).symm C.ε₀ C.epsilon_pos.le le_rfl
    ((L.norm_map _).trans_le hsmall) hlocal hζ
  obtain ⟨v, hv, hb⟩ := coefficientRgSampledSuffixBeta_hasDerivAt_of_proposition2
    C C.calculusMemoryConstant r E P n C.ε₀ F (L dI) t hF hP
  refine ⟨v, hv.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_), ?_⟩
  · change _ = jetFlowLocalEncode (jetFlowBetaFromWithSampling
        (jetKernelCanonicalIntegration r) E P (F u).val n)
    rw [show (F u).val = (I u).val from jetKernelParameterIsometry_val _ _ _ _ _,
      coefficientRgReferenceSampler_suffixBeta_eq D g H _ k n]
    change jetFlowLocalEncode ((G.betaKernel j (H.normalization j) (V u)).localReadout _) =
      jetFlowLocalEncode ((((G.integration j (V u)).normalize (H.normalization j)).add
        (((V u).normalize (H.normalization j)).smul (-1))).localReadout _)
    rw [G.integration_sub_input]
  · simpa only [L.norm_map] using hb

end TiltedIsing.Impl.RG
