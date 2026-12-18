-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryBetaIdentification
public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryLipschitz
public import TiltedIsing.Impl.RG.JetKernelJointStepBounds
public import TiltedIsing.Impl.RG.JetKernelHistoryInitialContraction
import Mathlib.Tactic

/-! # Uniform joint one-step derivative and Hessian constants

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The ball has a fixed
normalization reserve and a fixed full-input reserve, uniformly in scale.
Both derivative bounds include the normalization-dependent carry.
-/

public section
open Classical Metric
namespace TiltedIsing.Impl.RG

/-- A common irrelevant-state ball for all admissible histories. -/
@[expose] noncomputable def JetFlowConstants.calculusFlowRadius (C : JetFlowConstants) : ℝ :=
  3 * C.cS * C.ε₀ + C.C₁ * (C.CLoc * C.ε₀) ^ 2

/-- A strictly positive joint-step ball independent of the scale. -/
@[expose] noncomputable def JetFlowConstants.calculusStepRadius (C : JetFlowConstants) : ℝ :=
  min (1 / 384) (((C.c₁ / C.cΓ)⁻¹ - C.inputRadius) / (2 * (1 + C.CLoc)))

/-- The full-input norm on that common ball. -/
@[expose] noncomputable def JetFlowConstants.calculusStepInput (C : JetFlowConstants) : ℝ :=
  C.inputRadius + (1 + C.CLoc) * C.calculusStepRadius

/-- The actual linear-plus-quadratic one-step bound on the common ball. -/
@[expose] noncomputable def JetFlowConstants.calculusStepOutput (C : JetFlowConstants) : ℝ :=
  (2 : ℝ) ^ (-(15 / 16 : ℝ)) * (C.calculusFlowRadius + C.calculusStepRadius) +
    C.cR * (jetKernelSelfConstant C.cΓ C.ρ + 2 * (C.c₁ / C.cΓ) * C.calculusStepInput) * C.calculusStepInput

/-- Uniform operator bound for one history insertion. -/
@[expose] noncomputable def JetFlowConstants.calculusFirstConstant (C : JetFlowConstants) : ℝ :=
  2 * C.calculusStepOutput / C.calculusStepRadius

/-- Uniform operator bound for the full one-step Hessian. -/
@[expose] noncomputable def JetFlowConstants.calculusSecondConstant (C : JetFlowConstants) : ℝ :=
  16 * C.calculusStepOutput / C.calculusStepRadius ^ 2

/-- Both reserves of the common joint-step ball are strict. -/
theorem jetFlow_calculus_step_reserves (C : JetFlowConstants) (hcR : 1 ≤ C.cR) :
    0 < C.calculusStepRadius ∧ C.calculusStepRadius ≤ 1 / 384 ∧
      0 ≤ C.calculusStepInput ∧ (C.c₁ / C.cΓ) * C.calculusStepInput < 1 := by
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hlam : 0 < C.c₁ / C.cΓ := div_pos C.c₁_pos C.cΓ_pos
  have hs := jetFlowConstants_inputRadius_small C hcR
  have hN : 0 ≤ C.inputRadius := by
    have hh := jetFlowConstants_input_norm_radius C 0 0 (by norm_num) C.epsilon_pos.le
      (by norm_num) (by simp) 0
    simpa using hh
  have hgap : 0 < (C.c₁ / C.cΓ)⁻¹ - C.inputRadius := by
    apply sub_pos.mpr
    rw [← one_div]
    exact (lt_div_iff₀ hlam).mpr (by nlinarith only [hs])
  have hr : 0 < C.calculusStepRadius :=
    lt_min (by norm_num) (div_pos hgap (by positivity))
  have hrle : C.calculusStepRadius ≤ 1 / 384 := min_le_left _ _
  have hrnum : 2 * (1 + C.CLoc) * C.calculusStepRadius ≤ (C.c₁ / C.cΓ)⁻¹ - C.inputRadius := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (1 + C.CLoc))).mp
      (show C.calculusStepRadius ≤ ((C.c₁ / C.cΓ)⁻¹ - C.inputRadius) / (2 * (1 + C.CLoc)) from min_le_right _ _)
    nlinarith only [hh]
  refine ⟨hr, hrle, by unfold JetFlowConstants.calculusStepInput; positivity, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hrnum hlam.le
  have hinv := mul_inv_cancel₀ hlam.ne'
  unfold JetFlowConstants.calculusStepInput
  nlinarith only [hh, hinv, hs]

/-- The common one-step majorant and its Cauchy constants are nonnegative. -/
theorem jetFlow_calculus_step_constants_nonneg (C : JetFlowConstants) (hcR : 1 ≤ C.cR) :
    0 ≤ C.calculusStepOutput ∧ 0 ≤ C.calculusFirstConstant ∧ 0 ≤ C.calculusSecondConstant := by
  have hr := jetFlow_calculus_step_reserves C hcR
  have hr0 : 0 ≤ C.calculusStepRadius := hr.1.le
  have hN : 0 ≤ C.calculusStepInput := hr.2.2.1
  have hq : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hR : 0 ≤ C.cR := (by norm_num : (0 : ℝ) ≤ 1).trans hcR
  have hC₁ : 0 ≤ C.C₁ := by unfold JetFlowConstants.C₁; positivity [C.c₁_pos, C.cΓ_pos]
  have hlam : 0 ≤ C.c₁ / C.cΓ := (div_pos C.c₁_pos C.cΓ_pos).le
  have hCs : 0 ≤ jetKernelSelfConstant C.cΓ C.ρ := by
    unfold jetKernelSelfConstant
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    positivity
  have hF : 0 ≤ C.calculusFlowRadius := by unfold JetFlowConstants.calculusFlowRadius; positivity [C.cS_pos, C.epsilon_pos]
  have hO : 0 ≤ C.calculusStepOutput := by unfold JetFlowConstants.calculusStepOutput; positivity
  exact ⟨hO, div_nonneg (by positivity) hr.1.le, div_nonneg (by positivity) (sq_nonneg _)⟩

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetFlow_calculus_step_reserves`

```lean
theorem jetFlow_calculus_step_reserves (C: JetFlowConstants) (hcR: 1 ≤ C.cR):
 0 < C.calculusStepRadius ∧ C.calculusStepRadius ≤ 1 / 384 ∧
 0 ≤ C.calculusStepInput ∧ (C.c₁ / C.cΓ) * C.calculusStepInput < 1
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetFlow_calculus_step_constants_nonneg`

```lean
theorem jetFlow_calculus_step_constants_nonneg (C: JetFlowConstants) (hcR: 1 ≤ C.cR):
 0 ≤ C.calculusStepOutput ∧ 0 ≤ C.calculusFirstConstant ∧ 0 ≤ C.calculusSecondConstant
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
