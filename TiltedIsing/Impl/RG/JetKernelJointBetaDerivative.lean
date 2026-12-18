-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # Sharp input directions of the joint beta map

 The beta differential is estimated before
trimming; its scale factor is precisely the source readout constant.
-/

public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
  (CL : ℝ) (hCL : 0 ≤ CL)
  (hbound : ∀ K : JetKernel p, K.FiniteAt Q.κ Q.ρ (Q.s / 2) →
    ENNReal.ofReal ((K.localReadout (Q.s / 2)).magnitude : ℝ) ≤
      ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ (Q.s / 2))

/-- At fixed normalization the two analytic beta realizations agree
on the full small-input domain. -/
theorem JetKernelTreeShellControl.jointBetaReadoutMap_eq_fixed
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hr : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (V : JetKernelFiniteInputSpace p Q) (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    S.jointBetaReadoutMap Q hκ hreserve CL hCL hbound (V, ζ) =
      S.betaReadoutMap Q hκ (1 / 96) ζ (by norm_num) hζ hr CL hCL hbound V := by
  rw [S.jointBetaReadoutMap_eq Q hκ hreserve CL hCL hbound V ζ hsmall,
    S.betaReadoutMap_eq Q hκ (1 / 96) ζ (by norm_num) hζ hr CL hCL hbound V hsmall]
  congr 2
  apply JetKernel.ext_value
  funext n a x
  change _ * ((_ + _) + _) + (-1 : ℂ) * (_ * _) = _ * _ + _ * _
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The full joint beta derivative on zero-normalization directions
retains the exact unary-plus-branching derivative constant. -/
theorem JetKernelTreeShellControl.jointHistoryBeta_fderiv_input_norm_le
    (ζ η : ℂ) (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hr : (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector)
    (hsmall : (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ < 1)
    (J : JetKernelTreeFiniteSpace p Q) (M : JetFlowLocalVector) :
    ‖fderiv ℂ (S.jointHistoryBeta Q hκ hreserve CL hCL hbound ζ)
      ((I, l), η) ((J, M), 0)‖ ≤
        CL * Q.ρ⁻¹ ^ 2 * (jetKernelSelfConstant cΓ Q.ρ +
          4 * (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖) *
            ‖jetKernelFlowInputChart p Q (J, M)‖ := by
  let A := jetKernelFlowInputChart p Q
  let F := S.jointHistoryBeta Q hκ hreserve CL hCL hbound ζ
  let f := fun y : JetKernelTreeFiniteSpace p Q × JetFlowLocalVector => F (y, η)
  let b := fun y : JetKernelTreeFiniteSpace p Q × JetFlowLocalVector =>
    S.betaReadoutMap Q hκ (1 / 96) (ζ + η) (by norm_num) hζ.le hr CL hCL hbound (A y)
  have hc : ContinuousAt (fun y : JetKernelTreeFiniteSpace p Q × JetFlowLocalVector =>
      (c₁ / cΓ) * ‖A y‖) (I, l) := by fun_prop
  have he : f =ᶠ[𝓝 (I, l)] b := by
    filter_upwards [hc.eventually_lt_const hsmall] with y hy
    exact S.jointBetaReadoutMap_eq_fixed Q hκ hreserve CL hCL hbound (ζ + η) hζ.le hr (A y) hy.le
  obtain ⟨L, hL, hb⟩ := S.betaReadoutMap_hasFDerivAt Q hκ (1 / 96) (ζ + η)
    (by norm_num) hζ.le hr CL hCL hbound (A (I, l)) hsmall.le
  have hf : HasFDerivAt f (L.comp A) (I, l) :=
    (hL.comp (I, l) A.hasFDerivAt).congr_of_eventuallyEq he
  have hV : ‖A (I, l)‖ < (c₁ / cΓ)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ (div_pos S.line_pos S.gram_pos)).mpr (by nlinarith only [hsmall])
  have hz : ζ + η ≠ 0 := by
    intro hz
    rw [hz] at hζ
    norm_num at hζ
  have hfull := (S.jointHistoryBeta_analyticAt Q hκ hreserve CL hCL hbound ζ I l η hz hV).differentiableAt.hasFDerivAt
  let T : (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) →L[ℂ]
      (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ := (ContinuousLinearMap.id ℂ _).prod 0
  have hin : HasFDerivAt (fun y : JetKernelTreeFiniteSpace p Q × JetFlowLocalVector => (y, η)) T (I, l) :=
    (hasFDerivAt_id (I, l)).prodMk (hasFDerivAt_const η (I, l))
  have hcomp := hfull.comp (I, l) hin
  have hdEq := congrArg (fun B : (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) →L[ℂ]
      JetFlowLocalVector => B (J, M)) (hcomp.unique hf)
  change fderiv ℂ F ((I, l), η) ((J, M), 0) = L (A (J, M)) at hdEq
  rw [hdEq]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernelTreeShellControl.jointBetaReadoutMap_eq_fixed`

```lean
theorem JetKernelTreeShellControl.jointBetaReadoutMap_eq_fixed
 (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
 (hr: (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
 (V: JetKernelFiniteInputSpace p Q) (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 S.jointBetaReadoutMap Q hκ hreserve CL hCL hbound (V, ζ) =
 S.betaReadoutMap Q hκ (1 / 96) ζ (by norm_num) hζ hr CL hCL hbound V
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernelTreeShellControl.jointHistoryBeta_fderiv_input_norm_le`

```lean
theorem JetKernelTreeShellControl.jointHistoryBeta_fderiv_input_norm_le
 (ζ η : ℂ) (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hr: (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
 (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector)
 (hsmall: (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ < 1)
 (J: JetKernelTreeFiniteSpace p Q) (M: JetFlowLocalVector):
 ‖fderiv ℂ (S.jointHistoryBeta Q hκ hreserve CL hCL hbound ζ)
 ((I, l), η) ((J, M), 0)‖ ≤
 CL * Q.ρ⁻¹ ^ 2 * (jetKernelSelfConstant cΓ Q.ρ +
 4 * (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖) *
 ‖jetKernelFlowInputChart p Q (J, M)‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
