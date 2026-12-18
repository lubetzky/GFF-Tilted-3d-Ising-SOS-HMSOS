-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistorySharpLocal
public import TiltedIsing.Impl.RG.JetKernelJointBetaDerivative
public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryBeta
import Mathlib.Tactic

/-! # Beta variations along a closed prescribed history

 The actual beta witness is differentiated
through the finite trajectory and the final local selector.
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

variable (hread : ∀ K : JetKernel p, K.FiniteAt C.κ C.ρ (infraredScale D j / 2) →
    ENNReal.ofReal ((K.localReadout (infraredScale D j / 2)).magnitude : ℝ) ≤
      ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ (infraredScale D j / 2))

/-- The uniform beta differential constant, with no trimming factor. -/
@[expose] noncomputable def JetFlowConstants.calculusBetaConstant (C : JetFlowConstants) : ℝ :=
  C.CL * C.ρ⁻¹ ^ 2 * (jetKernelSelfConstant C.cΓ C.ρ + 4 * (C.c₁ / C.cΓ) * C.inputRadius)

include bounds

/-- Analyticity of the actual beta witness at a closed admissible history. -/
theorem jetKernelFiniteHistoryBetaMap_analyticAt_admissible
    (I₀ : JetKernelTreeFlowSpace p C D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀) :
    AnalyticAt ℂ (jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread) (I₀, 0) := by
  let Q := jetKernelTreeFlowNormParameters C D j
  let a : Fin (j + 1) := ⟨j, by omega⟩
  let P := jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j a
  let R := jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j a
  let I := jetKernelFiniteHistoryMap C g D H j S hd htrim j (by omega) (I₀, 0)
  let l := jetFlowLocalEncode (H.localCoefficients j)
  have hn := jetKernelHistoryStagePoint_input_norm_le C bounds g D H j S hd htrim I₀ hI hlocal hζ j le_rfl
  have hv : ‖jetKernelFlowInputChart p Q (I, l)‖ < (C.c₁ / C.cΓ)⁻¹ := by
    rw [← one_div]
    apply (lt_div_iff₀ (div_pos C.c₁_pos C.cΓ_pos)).mpr
    have ht := (mul_le_mul_of_nonneg_left hn (div_pos C.c₁_pos C.cΓ_pos).le).trans_lt
      (jetFlowConstants_inputRadius_small C bounds.cR_ge_one)
    have ht' : (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ < 1 := by
      simpa only [Q, I, l, jetKernelHistoryStagePoint] using ht
    nlinarith only [ht']
  have hz : H.normalization j + 0 ≠ 0 := by
    intro hz
    have hh := (hζ j le_rfl).trans bounds.radius_le
    simp only [add_zero] at hz
    rw [hz] at hh
    norm_num at hh
  have hB := (S j le_rfl).jointHistoryBeta_analyticAt Q C.κ_pos
    (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le hread (H.normalization j) I l 0 hz hv
  have hF := (jetKernelHistoryJetControl_of_admissible C bounds g D H j S hd htrim I₀ hI hlocal hζ).trajectory_analytic j (by omega)
  have hla : AnalyticAt ℂ (fun x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j => l + P x) (I₀, 0) :=
    analyticAt_const.add (P.analyticAt (I₀, 0))
  exact hB.comp_of_eq ((hF.prod hla).prod (R.analyticAt (I₀, 0))) (by
    simp only [I, l, P, R, jetFlowLocalSelector, jetFlowNormalizationSelector, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero])

set_option backward.isDefEq.respectTransparency false in
/-- Exact chain rule for the actual beta witness. -/
theorem jetKernelFiniteHistoryBetaMap_fderiv_step
    (I₀ : JetKernelTreeFlowSpace p C D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
    (v : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) :
    let Q := jetKernelTreeFlowNormParameters C D j
    let a : Fin (j + 1) := ⟨j, by omega⟩
    fderiv ℂ (jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread) (I₀, 0) v =
      fderiv ℂ ((S j le_rfl).jointHistoryBeta Q C.κ_pos
        (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le hread (H.normalization j))
        (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ j le_rfl)
          ((fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim j (by omega)) (I₀, 0) v,
            jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j a v),
              jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j a v) := by
  dsimp only
  let Q := jetKernelTreeFlowNormParameters C D j
  let a : Fin (j + 1) := ⟨j, by omega⟩
  let P := jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j a
  let R := jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j a
  have hn := jetKernelHistoryStagePoint_input_norm_le C bounds g D H j S hd htrim I₀ hI hlocal hζ j le_rfl
  have hv : ‖jetKernelFlowInputChart p Q
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ j le_rfl).1‖ < (C.c₁ / C.cΓ)⁻¹ := by
    rw [← one_div]
    apply (lt_div_iff₀ (div_pos C.c₁_pos C.cΓ_pos)).mpr
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hn (div_pos C.c₁_pos C.cΓ_pos).le).trans_lt
      (jetFlowConstants_inputRadius_small C bounds.cR_ge_one)
  have hz : H.normalization j + 0 ≠ 0 := by
    intro hz
    have hh := (hζ j le_rfl).trans bounds.radius_le
    simp only [add_zero] at hz
    rw [hz] at hh
    norm_num at hh
  have hB := (S j le_rfl).jointHistoryBeta_analyticAt Q C.κ_pos
    (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le hread (H.normalization j)
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ j le_rfl).1.1
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ j le_rfl).1.2 0 hz hv
  have hF := (jetKernelHistoryJetControl_of_admissible C bounds g D H j S hd htrim I₀ hI hlocal hζ).trajectory_analytic j (by omega)
  have hP : P (I₀, 0) = 0 := rfl
  have hR : R (I₀, 0) = 0 := rfl
  have he := jetFderiv_joint_history_step
    (jetKernelFiniteHistoryMap C g D H j S hd htrim j (by omega)) P R
    (jetFlowLocalEncode (H.localCoefficients j))
    ((S j le_rfl).jointHistoryBeta Q C.κ_pos (jetFlowConstants_normalization_one_reserve C)
      C.CL C.CL_pos.le hread (H.normalization j))
    (I₀, 0) v hF
    (by simpa only [jetKernelHistoryStagePoint, hP, hR, add_zero] using hB)
  unfold jetKernelFiniteHistoryBetaMap
  simpa only [jetKernelHistoryStagePoint, Q, P, R, a,
    jetFlowLocalSelector, jetFlowNormalizationSelector, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero] using he

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelFiniteHistoryBetaMap_analyticAt_admissible`

```lean
theorem jetKernelFiniteHistoryBetaMap_analyticAt_admissible
 (I₀ : JetKernelTreeFlowSpace p C D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀):
 AnalyticAt ℂ (jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread) (I₀, 0)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryBetaMap_fderiv_step`

```lean
theorem jetKernelFiniteHistoryBetaMap_fderiv_step
 (I₀ : JetKernelTreeFlowSpace p C D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
 (v: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j):
 let Q := jetKernelTreeFlowNormParameters C D j
 let a: Fin (j + 1) := ⟨j, by omega⟩
 fderiv ℂ (jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread) (I₀, 0) v =
 fderiv ℂ ((S j le_rfl).jointHistoryBeta Q C.κ_pos
 (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le hread (H.normalization j))
 (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ j le_rfl)
 ((fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim j (by omega)) (I₀, 0) v,
 jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j a v),
 jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j a v)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
