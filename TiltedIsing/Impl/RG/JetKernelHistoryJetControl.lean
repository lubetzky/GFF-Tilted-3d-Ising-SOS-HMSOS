-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelAdmissibleHistoryPoint
public import TiltedIsing.Impl.RG.JetKernelJointIrrelevantDerivative
public import TiltedIsing.Impl.RG.JetKernelJointHistoryChain
import Mathlib.Tactic

/-! # Proved finite-history jet control

Theorem 5.17 [`thm:conditional-renormalized-trees`]. This proof bundle contains
the actual analytic trajectories and one-step derivatives. Its existence
is proved from the primitive data and chosen constants below.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))

/-- The actual joint input to a controlled step at the unperturbed
prescribed history and independently variable initial kernel. -/
@[expose] noncomputable def jetKernelHistoryStagePoint
    (I₀ : JetKernelTreeFlowSpace p C D 0) (h : ℕ) (hh : h ≤ j) :
    (JetKernelTreeFlowSpace p C D h × JetFlowLocalVector) × ℂ :=
  ((jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) (I₀, 0),
    jetFlowLocalEncode (H.localCoefficients h)), 0)

/-- Quantitative control of actual derivatives, proved below rather
than added as a hypothesis to a source result. -/
structure JetKernelHistoryJetControl (I₀ : JetKernelTreeFlowSpace p C D 0) : Prop where
  trajectory_analytic : ∀ h (hh : h ≤ j + 1),
    AnalyticAt ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh) (I₀, 0)
  step_analytic : ∀ h (hh : h ≤ j),
    AnalyticAt ℂ (jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h))
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh)
  step_first_bound : ∀ h (hh : h ≤ j),
    ‖fderiv ℂ (jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h))
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh)‖ ≤ C.calculusFirstConstant
  step_second_bound : ∀ h (hh : h ≤ j),
    ‖fderiv ℂ (fderiv ℂ (jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h)))
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh)‖ ≤ C.calculusSecondConstant
  step_irrelevant_bound : ∀ h (hh : h ≤ j) (v : JetKernelTreeFlowSpace p C D h),
    ‖fderiv ℂ (jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h))
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh) ((v, 0), 0)‖ ≤ jetFlowDecay * ‖v‖

set_option backward.isDefEq.respectTransparency false in
/-- Construct all finite-history jet control from the closed source
history bounds and the actual initial irrelevant norm. -/
theorem jetKernelHistoryJetControl_of_admissible
    (I₀ : JetKernelTreeFlowSpace p C D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀) :
    JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀ := by
  have hctl := jetKernelFiniteHistoryMap_admissible_point C bounds g D H j S hd htrim I₀ hI hlocal hζ
  have hs := jetFlowConstants_inputRadius_small C bounds.cR_ge_one
  have hN0 : 0 ≤ C.inputRadius := by
    have hh := jetFlowConstants_input_norm_radius C 0 0 (by norm_num) C.epsilon_pos.le
      (by norm_num) (by simp) 0
    simpa using hh
  have hV (h : ℕ) (hh : h ≤ j) :
      ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h)
        (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1‖ ≤ C.inputRadius := by
    let Q := jetKernelTreeFlowNormParameters C D h
    let I := jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) (I₀, 0)
    have he : (jetKernelFlowInputChart p Q (I, jetFlowLocalEncode (H.localCoefficients h))).val =
        (JetKernel.localize p (infraredScale D h) (H.localCoefficients h)).add
          (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I₀.val h) := by
      rw [jetKernelFlowInputChart_kernel, show I.val = _ from (hctl.2 h (by omega)).1]
      apply JetKernel.ext_value
      funext n a z
      exact add_comm _ _
    have hb := hctl.1 h hh
    rw [← he] at hb
    change (jetKernelFlowInputChart p Q (I, jetFlowLocalEncode (H.localCoefficients h))).val.normAt Q.κ Q.ρ Q.s ≤ _ at hb
    rw [jetKernelFiniteInputSpace_norm_eq Q] at hb
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    simpa only [Q, I, jetKernelHistoryStagePoint,
      ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hN0] using ht
  have hjets (h : ℕ) (hh : h ≤ j) :=
    jetKernelControlledJointStep_uniform_jets C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h)
      (jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) (I₀, 0))
      (jetFlowLocalEncode (H.localCoefficients h)) (hctl.2 h (by omega)).2.2 (hV h hh) (hζ h hh)
  refine ⟨(fun h hh => (hctl.2 h hh).2.1), (fun h hh => (hjets h hh).1),
    (fun h hh => (hjets h hh).2.1), (fun h hh => (hjets h hh).2.2), ?_⟩
  intro h hh v
  let Q := jetKernelTreeFlowNormParameters C D h
  have hnear : ‖H.normalization h - 1‖ < 1 / 96 := by linarith [hζ h hh, bounds.radius_le]
  have hr : (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    have hz := jetSharp_normalization_reserve _ hnear.le
    linarith [C.gram_reserve]
  have hsmall : (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1‖ < 1 :=
    (mul_le_mul_of_nonneg_left (hV h hh) (div_pos C.c₁_pos C.cΓ_pos).le).trans_lt hs
  have hcRp : 0 < C.cR := lt_of_lt_of_le zero_lt_one bounds.cR_ge_one
  have hb := (S h hh).jointHistoryStep_fderiv_irrelevant_norm_le Q C.κ_pos D (h + 1) (hd h hh)
    C.gram_reserve C.cR hcRp
    (by intro K; simpa only [Q, jetKernelTreeFlowNormParameters, infraredScale_succ]
          using bounds.trim_bound D h (hd h hh) p K) (H.normalization h) 0
    (by simpa only [add_zero] using hnear)
    (by simpa only [Q, jetKernelTreeFlowNormParameters, add_zero] using hr)
    (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1.1
    (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1.2 hsmall v
  apply hb.trans
  exact mul_le_mul_of_nonneg_right
    (jetFlowConstants_derivative_rate_le C _ (hV h hh)) (norm_nonneg v)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernelHistoryJetControl`

```lean
structure JetKernelHistoryJetControl (I₀ : JetKernelTreeFlowSpace p C D 0): Prop where
 trajectory_analytic: ∀ h (hh: h ≤ j + 1),
 AnalyticAt ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh) (I₀, 0)
 step_analytic: ∀ h (hh: h ≤ j),
 AnalyticAt ℂ (jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h))
 (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh)
 step_first_bound: ∀ h (hh: h ≤ j),
 ‖fderiv ℂ (jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h))
 (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh)‖ ≤ C.calculusFirstConstant
 step_second_bound: ∀ h (hh: h ≤ j),
 ‖fderiv ℂ (fderiv ℂ (jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h)))
 (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh)‖ ≤ C.calculusSecondConstant
 step_irrelevant_bound: ∀ h (hh: h ≤ j) (v: JetKernelTreeFlowSpace p C D h),
 ‖fderiv ℂ (jetKernelControlledJointStep C bounds (g h) D h (S h hh) (hd h hh) (H.normalization h))
 (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh) ((v, 0), 0)‖ ≤ jetFlowDecay * ‖v‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelHistoryJetControl_of_admissible`

```lean
theorem jetKernelHistoryJetControl_of_admissible
 (I₀ : JetKernelTreeFlowSpace p C D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀):
 JetKernelHistoryJetControl C bounds g D H j S hd htrim I₀
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
