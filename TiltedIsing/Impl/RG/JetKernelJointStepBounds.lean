-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointStepIdentification
public import TiltedIsing.Impl.RG.JetKernelAnalyticHessianBound
import Mathlib.Tactic

/-! # Quantitative bounds for the joint analytic step

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The joint contracted map
is bounded by the actual series, with its normalization variable
included. The carry bound uses the two distinct scale norms.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ)
  (hd : JetSamplingKernel.Valid D k)
  (hgram : 4 * (Real.sqrt cΓ / Q.ρ) ≤ 0.09)
  (cR : ℝ) (hcR : 0 ≤ cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

set_option backward.isDefEq.respectTransparency false in
/-- The full normalized contracted series has a uniform linear-plus-
quadratic bound throughout its actual joint analyticity domain. -/
theorem JetKernelTreeShellControl.jointHistoryNonlinear_norm_le
    (ζ : ℂ) (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector) (η : ℂ)
    (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hsmall : (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1) :
    ‖S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ ((I, l), η)‖ ≤
      cR * (jetKernelSelfConstant cΓ Q.ρ +
        2 * (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖) *
          ‖jetKernelFlowInputChart p Q (I, l)‖ := by
  let V := jetKernelFlowInputChart p Q (I, l)
  let G := jetKernelCanonicalIntegration (fun _ => g)
  have hlam : 0 ≤ c₁ / cΓ := (div_pos S.line_pos S.gram_pos).le
  have hV : V.val.normAt Q.κ Q.ρ Q.s = ENNReal.ofReal ‖V‖ :=
    jetKernelFiniteInputSpace_norm_eq Q V
  have hA := S.oneStepEstimate Q.ρ (1 / 96) (ζ + η) Q.rho_pos (by norm_num)
  have hr : (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1 := by
    have hz := jetSharp_normalization_reserve (ζ + η) hζ.le
    linarith
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hS := G.selfPart_pretrimNorm_le_of_oneStepNormEstimate 0 Q.κ Q.ρ Q.s c₁ cΓ
    jetKernelOneStepSelfConstant (1 / 96) (ζ + η) hA hζ.le hr V.val
  have hB := G.branchingPart_quadratic_bound_of_oneStepNormEstimate 0 Q.κ Q.ρ Q.s c₁ cΓ
    jetKernelOneStepSelfConstant (1 / 96) (ζ + η) hA hζ.le hr V.val ‖V‖
    (norm_nonneg _) hV.le (div_pos S.line_pos S.gram_pos).le hsmall
  let N := S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ ((I, l), η)
  have hb : N.val.normAt Q.κ Q.ρ (Q.s / 2) ≤ ENNReal.ofReal
      (cR * (jetKernelSelfConstant cΓ Q.ρ + 2 * (c₁ / cΓ) * ‖V‖) * ‖V‖) := by
    rw [S.jointHistoryNonlinear_kernel Q hκ D k hd hgram cR hcR htrim ζ I l η hζ hsmall]
    apply (JetKernel.add_normAt_le _ _ _ _ _ (half_pos Q.scale_pos).le).trans
    apply (add_le_add ((htrim _).trans (mul_le_mul_right (hS.trans
      (mul_le_mul_right hV.le _)) _)) ((htrim _).trans (mul_le_mul_right hB _))).trans
    rw [← ENNReal.ofReal_mul' (norm_nonneg V), ← ENNReal.ofReal_mul hcR,
      ← ENNReal.ofReal_mul hcR, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold jetKernelSelfConstant
    ring_nf
    rfl
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by unfold jetKernelSelfConstant; positivity)] at hh
  exact hh

/-- The carry's normalization dependence retains the sharp norm bound. -/
theorem jetKernelJointCarry_norm_le
    (ζ : ℂ) (I : JetKernelTreeFiniteSpace p Q) (hζ : ‖ζ - 1‖ < 1 / 96) :
    ‖jetKernelJointCarry p Q hκ.le (I, ζ)‖ ≤
      (2 : ℝ) ^ (-(15 / 16 : ℝ)) * ‖I‖ := by
  have hb := I.property.1.carry_bound ζ hζ.le Q.κ Q.ρ Q.s hκ.le Q.rho_pos.le Q.scale_pos
  have hh := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top I.property.2.ne) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)] at hh
  change ((jetKernelJointCarry p Q hκ.le (I, ζ)).val.normAt _ _ _).toReal ≤ _
  rw [jetKernelJointCarry_kernel p Q hκ.le I ζ hζ]
  exact hh

/-- Uniform one-step size control for all three history-variable blocks. -/
theorem JetKernelTreeShellControl.jointHistoryStep_norm_le
    (ζ : ℂ) (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector) (η : ℂ)
    (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hsmall : (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1) :
    ‖S.jointHistoryStep Q hκ D k hd hgram cR hcR htrim ζ ((I, l), η)‖ ≤
      (2 : ℝ) ^ (-(15 / 16 : ℝ)) * ‖I‖ +
        cR * (jetKernelSelfConstant cΓ Q.ρ +
          2 * (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖) *
            ‖jetKernelFlowInputChart p Q (I, l)‖ :=
  (norm_add_le _ _).trans (add_le_add (jetKernelJointCarry_norm_le Q hκ (ζ + η) I hζ)
    (S.jointHistoryNonlinear_norm_le Q hκ D k hd hgram cR hcR htrim ζ I l η hζ hsmall))

/-- A common small-input ball bounds the Hessian of the actual joint
step, including normalization derivatives of its carry. Only input-domain
inequalities occur in the premises; the Hessian estimate is a conclusion. -/
theorem JetKernelTreeShellControl.jointHistoryStep_hessian_norm_le_of_ball
    (ζ : ℂ) (x : (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ)
    (r M N : ℝ) (hr : 0 < r) (hN : 0 ≤ N)
    (hsmall : (c₁ / cΓ) * N < 1)
    (hball : ∀ y ∈ Metric.ball x r,
      ‖y.1.1‖ ≤ M ∧ ‖jetKernelFlowInputChart p Q y.1‖ ≤ N ∧
        ‖ζ + y.2 - 1‖ < 1 / 96) :
    ‖fderiv ℂ (fderiv ℂ
      (S.jointHistoryStep Q hκ D k hd hgram cR hcR htrim ζ)) x‖ ≤
        16 * ((2 : ℝ) ^ (-(15 / 16 : ℝ)) * M +
          cR * (jetKernelSelfConstant cΓ Q.ρ + 2 * (c₁ / cΓ) * N) * N) / r ^ 2 := by
  have hlam : 0 ≤ c₁ / cΓ := (div_pos S.line_pos S.gram_pos).le
  have hCs : 0 ≤ jetKernelSelfConstant cΓ Q.ρ := by
    unfold jetKernelSelfConstant
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    positivity
  apply jetAnalytic_hessian_norm_le_of_ball_bound _ x r _ hr
  · intro y hy
    have hb := hball y hy
    apply S.jointHistoryStep_analyticAt Q hκ D k hd hgram cR hcR htrim
      ζ y.1.1 y.1.2 y.2 hb.2.2
    rw [← one_div]
    apply (lt_div_iff₀ (div_pos S.line_pos S.gram_pos)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hb.2.1 hlam, hsmall]
  · intro y hy
    have hb := hball y hy
    have hysmall : (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q y.1‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hb.2.1 hlam).trans hsmall.le
    apply (S.jointHistoryStep_norm_le Q hκ D k hd hgram cR hcR htrim
      ζ y.1.1 y.1.2 y.2 hb.2.2 hysmall).trans
    apply add_le_add (mul_le_mul_of_nonneg_left hb.1 (Real.rpow_nonneg (by norm_num) _))
    apply mul_le_mul _ hb.2.1 (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hb.2.1
        (by positivity : 0 ≤ 2 * (c₁ / cΓ)))) hcR

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernelTreeShellControl.jointHistoryNonlinear_norm_le`

```lean
theorem JetKernelTreeShellControl.jointHistoryNonlinear_norm_le
 (ζ : ℂ) (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector) (η : ℂ)
 (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hsmall: (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1):
 ‖S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ ((I, l), η)‖ ≤
 cR * (jetKernelSelfConstant cΓ Q.ρ +
 2 * (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖) *
 ‖jetKernelFlowInputChart p Q (I, l)‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelJointCarry_norm_le`

```lean
theorem jetKernelJointCarry_norm_le
 (ζ : ℂ) (I: JetKernelTreeFiniteSpace p Q) (hζ : ‖ζ - 1‖ < 1 / 96):
 ‖jetKernelJointCarry p Q hκ.le (I, ζ)‖ ≤
 (2 : ℝ) ^ (-(15 / 16 : ℝ)) * ‖I‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernelTreeShellControl.jointHistoryStep_norm_le`

```lean
theorem JetKernelTreeShellControl.jointHistoryStep_norm_le
 (ζ : ℂ) (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector) (η : ℂ)
 (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hsmall: (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1):
 ‖S.jointHistoryStep Q hκ D k hd hgram cR hcR htrim ζ ((I, l), η)‖ ≤
 (2 : ℝ) ^ (-(15 / 16 : ℝ)) * ‖I‖ +
 cR * (jetKernelSelfConstant cΓ Q.ρ +
 2 * (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖) *
 ‖jetKernelFlowInputChart p Q (I, l)‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernelTreeShellControl.jointHistoryStep_hessian_norm_le_of_ball`

```lean
theorem JetKernelTreeShellControl.jointHistoryStep_hessian_norm_le_of_ball
 (ζ : ℂ) (x: (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ)
 (r M N: ℝ) (hr: 0 < r) (hN: 0 ≤ N)
 (hsmall: (c₁ / cΓ) * N < 1)
 (hball: ∀ y ∈ Metric.ball x r,
 ‖y.1.1‖ ≤ M ∧ ‖jetKernelFlowInputChart p Q y.1‖ ≤ N ∧
 ‖ζ + y.2 - 1‖ < 1 / 96):
 ‖fderiv ℂ (fderiv ℂ
 (S.jointHistoryStep Q hκ D k hd hgram cR hcR htrim ζ)) x‖ ≤
 16 * ((2 : ℝ) ^ (-(15 / 16 : ℝ)) * M +
 cR * (jetKernelSelfConstant cΓ Q.ρ + 2 * (c₁ / cΓ) * N) * N) / r ^ 2
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
