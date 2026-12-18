-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistoryBetaVariations
public import TiltedIsing.Impl.RG.JetKernelHistoryInitialVariations
import Mathlib.Tactic

/-! # Quantitative beta input variations

 The beta derivative is controlled on
the full actual input, with the readout factor paid once.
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

/-- The uniform beta constant is nonnegative. -/
theorem jetFlowConstants_calculusBetaConstant_nonneg (C : JetFlowConstants) :
    0 ≤ C.calculusBetaConstant := by
  have hN : 0 ≤ C.inputRadius := by
    have hh := jetFlowConstants_input_norm_radius C 0 0 (by norm_num) C.epsilon_pos.le
      (by norm_num) (by simp) 0
    simpa using hh
  have hs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  unfold JetFlowConstants.calculusBetaConstant jetKernelSelfConstant
  positivity [C.CL_pos, C.c₁_pos, C.cΓ_pos]

include bounds

set_option backward.isDefEq.respectTransparency false in
/-- Exact unary-plus-branching bound for the beta stage at a closed
admissible history, on any input direction with zero normalization mark. -/
theorem jetKernelHistoryStagePoint_beta_derivative_bound
    (I₀ : JetKernelTreeFlowSpace p C D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
    (J : JetKernelTreeFlowSpace p C D j) (M : JetFlowLocalVector) :
    let Q := jetKernelTreeFlowNormParameters C D j
    let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ j le_rfl
    ‖fderiv ℂ ((S j le_rfl).jointHistoryBeta Q C.κ_pos
      (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le hread (H.normalization j))
        x ((J, M), 0)‖ ≤
      C.CL * C.ρ⁻¹ ^ 2 * (jetKernelSelfConstant C.cΓ C.ρ +
        4 * (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q x.1‖) * ‖jetKernelFlowInputChart p Q (J, M)‖ := by
  dsimp only
  let Q := jetKernelTreeFlowNormParameters C D j
  have hN := jetKernelHistoryStagePoint_input_norm_le C bounds g D H j S hd htrim I₀ hI hlocal hζ j le_rfl
  have hz : ‖H.normalization j + (0 : ℂ) - 1‖ < 1 / 96 := by
    rw [add_zero]; exact (hζ j le_rfl).trans_lt (by linarith [bounds.radius_le])
  have hr : (2 * ‖H.normalization j + (0 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt C.cΓ / Q.ρ) ≤ 1 := by
    have hr := jetSharp_normalization_reserve (H.normalization j + 0) hz.le
    dsimp [Q, jetKernelTreeFlowNormParameters]
    linarith [C.gram_reserve]
  have hs : (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ j le_rfl).1‖ < 1 :=
    (mul_le_mul_of_nonneg_left hN (div_pos C.c₁_pos C.cΓ_pos).le).trans_lt
      (jetFlowConstants_inputRadius_small C bounds.cR_ge_one)
  exact (S j le_rfl).jointHistoryBeta_fderiv_input_norm_le Q C.κ_pos
    (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le hread (H.normalization j) 0 hz hr
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ j le_rfl).1.1
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ j le_rfl).1.2 hs J M

omit bounds in
/-- Adding no local direction embeds an irrelevant direction isometrically. -/
theorem jetKernelFlowInputChart_irrelevant_norm
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (J : JetKernelTreeFiniteSpace p Q) :
    ‖jetKernelFlowInputChart p Q (J, 0)‖ = ‖J‖ := by
  simp only [jetKernelFlowInputChart, ContinuousLinearMap.coprod_apply, map_zero, add_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Uniform initial-input beta short memory on the actual trajectory. -/
theorem jetKernelFiniteHistoryBetaMap_fderiv_initial_bound
    (I₀ : JetKernelTreeFlowSpace p C D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
    (v : JetKernelTreeFlowSpace p C D 0) :
    ‖fderiv ℂ (jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread) (I₀, 0) (v, 0)‖ ≤
      C.calculusBetaConstant * jetFlowDecay ^ j * ‖v‖ := by
  rw [jetKernelFiniteHistoryBetaMap_fderiv_step C bounds g D H j S hd htrim hread I₀ hI hlocal hζ]
  have hp : jetFlowLocalSelector (JetKernelTreeFlowSpace p C D 0) j ⟨j, by omega⟩ (v, 0) = 0 := rfl
  have hr : jetFlowNormalizationSelector (JetKernelTreeFlowSpace p C D 0) j ⟨j, by omega⟩ (v, 0) = 0 := rfl
  rw [hp, hr]
  apply (jetKernelHistoryStagePoint_beta_derivative_bound C bounds g D H j S hd htrim hread I₀ hI hlocal hζ _ 0).trans
  rw [jetKernelFlowInputChart_irrelevant_norm]
  have hn := jetKernelHistoryStagePoint_input_norm_le C bounds g D H j S hd htrim I₀ hI hlocal hζ j le_rfl
  have hb : C.CL * C.ρ⁻¹ ^ 2 * (jetKernelSelfConstant C.cΓ C.ρ +
      4 * (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D j)
        (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ j le_rfl).1‖) ≤ C.calculusBetaConstant := by
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hn (by positivity [C.c₁_pos, C.cΓ_pos]))) (by positivity [C.CL_pos])
  have hbeta : 0 ≤ C.calculusBetaConstant := jetFlowConstants_calculusBetaConstant_nonneg C
  have hf := jetKernelFiniteHistoryMap_fderiv_initial_bound_of_control C bounds g D H j S hd htrim I₀
    (jetKernelHistoryJetControl_of_admissible C bounds g D H j S hd htrim I₀ hI hlocal hζ) v j (by omega)
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hf hbeta).trans_eq (by ring))

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetFlowConstants_calculusBetaConstant_nonneg`

```lean
theorem jetFlowConstants_calculusBetaConstant_nonneg (C: JetFlowConstants):
 0 ≤ C.calculusBetaConstant
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelHistoryStagePoint_beta_derivative_bound`

```lean
theorem jetKernelHistoryStagePoint_beta_derivative_bound
 (I₀ : JetKernelTreeFlowSpace p C D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
 (J: JetKernelTreeFlowSpace p C D j) (M: JetFlowLocalVector):
 let Q := jetKernelTreeFlowNormParameters C D j
 let x := jetKernelHistoryStagePoint C g D H j S hd htrim I₀ j le_rfl
 ‖fderiv ℂ ((S j le_rfl).jointHistoryBeta Q C.κ_pos
 (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le hread (H.normalization j))
 x ((J, M), 0)‖ ≤
 C.CL * C.ρ⁻¹ ^ 2 * (jetKernelSelfConstant C.cΓ C.ρ +
 4 * (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q x.1‖) * ‖jetKernelFlowInputChart p Q (J, M)‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFlowInputChart_irrelevant_norm`

```lean
theorem jetKernelFlowInputChart_irrelevant_norm
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (J: JetKernelTreeFiniteSpace p Q):
 ‖jetKernelFlowInputChart p Q (J, 0)‖ = ‖J‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryBetaMap_fderiv_initial_bound`

```lean
theorem jetKernelFiniteHistoryBetaMap_fderiv_initial_bound
 (I₀ : JetKernelTreeFlowSpace p C D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
 (v: JetKernelTreeFlowSpace p C D 0):
 ‖fderiv ℂ (jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread) (I₀, 0) (v, 0)‖ ≤
 C.calculusBetaConstant * jetFlowDecay ^ j * ‖v‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
