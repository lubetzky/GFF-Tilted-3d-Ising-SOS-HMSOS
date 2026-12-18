-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointStepContraction
import Mathlib.Tactic

/-! # Sharp irrelevant directions inside the full joint derivative

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The global joint
operator need not contract on local or normalization directions. Its
restriction to irrelevant directions has the sharp one-step rate.
-/

public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
  (hgram : 4 * (Real.sqrt cΓ / Q.ρ) ≤ 0.09)
  (cR : ℝ) (hcR : 0 < cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

set_option backward.isDefEq.respectTransparency false in
/-- The full joint Fréchet derivative restricted to an irrelevant
direction has the literal carry-plus-contracted-series estimate. -/
theorem JetKernelTreeShellControl.jointHistoryStep_fderiv_irrelevant_norm_le
    (ζ η : ℂ) (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hr : (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector)
    (hsmall : (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ < 1)
    (v : JetKernelTreeFiniteSpace p Q) :
    ‖fderiv ℂ (S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ)
      ((I, l), η) ((v, 0), 0)‖ ≤
        ((2 : ℝ) ^ (-(15 / 16 : ℝ)) + cR *
          (jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) *
            ‖jetKernelFlowInputChart p Q (I, l)‖)) * ‖v‖ := by
  let F := S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ
  let f := fun J : JetKernelTreeFiniteSpace p Q => F ((J, l), η)
  let b := fun J : JetKernelTreeFiniteSpace p Q =>
    jetKernelFixedCarry p Q hκ.le (ζ + η) hζ.le J +
      S.nonlinearMap Q hκ D k hd (1 / 96) (ζ + η) (by norm_num) hζ.le hr cR hcR.le htrim
        (jetKernelIrrelevantInput p Q J + jetKernelLocalInput p Q l)
  have hc : ContinuousAt (fun J : JetKernelTreeFiniteSpace p Q =>
      (c₁ / cΓ) * ‖jetKernelIrrelevantInput p Q J + jetKernelLocalInput p Q l‖) I := by fun_prop
  have he : f =ᶠ[𝓝 I] b := by
    filter_upwards [hc.eventually_lt_const hsmall] with J hJ
    exact S.jointHistoryStep_eq_fixed Q hκ D k hd hgram cR hcR htrim ζ η hζ hr J l hJ.le
  obtain ⟨L, hL, hb⟩ := S.fixedIrrelevantStep_hasFDerivAt Q hκ D k hd (1 / 96)
    (ζ + η) (by norm_num) hζ.le hr cR hcR.le htrim hcR I l hsmall.le
  have hf : HasFDerivAt f L I := hL.congr_of_eventuallyEq he
  have hV : ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ (div_pos S.line_pos S.gram_pos)).mpr (by nlinarith only [hsmall])
  have hfull := S.jointHistoryStep_hasFDerivAt Q hκ D k hd hgram cR hcR.le htrim ζ I l η hζ hV
  let T : JetKernelTreeFiniteSpace p Q →L[ℂ]
      (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ :=
    ((ContinuousLinearMap.id ℂ _).prod 0).prod 0
  have hin : HasFDerivAt (fun J : JetKernelTreeFiniteSpace p Q => ((J, l), η)) T I :=
    ((hasFDerivAt_id I).prodMk (hasFDerivAt_const l I)).prodMk (hasFDerivAt_const η I)
  have hcomp := hfull.comp I hin
  have hdEq := congrArg (fun A : JetKernelTreeFiniteSpace p Q →L[ℂ]
      JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) => A v) (hcomp.unique hf)
  change fderiv ℂ F ((I, l), η) ((v, 0), 0) = L v at hdEq
  rw [hdEq]
  exact (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg v))

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernelTreeShellControl.jointHistoryStep_fderiv_irrelevant_norm_le`

```lean
theorem JetKernelTreeShellControl.jointHistoryStep_fderiv_irrelevant_norm_le
 (ζ η : ℂ) (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hr: (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
 (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector)
 (hsmall: (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ < 1)
 (v: JetKernelTreeFiniteSpace p Q):
 ‖fderiv ℂ (S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ)
 ((I, l), η) ((v, 0), 0)‖ ≤
 ((2 : ℝ) ^ (-(15 / 16 : ℝ)) + cR *
 (jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) *
 ‖jetKernelFlowInputChart p Q (I, l)‖)) * ‖v‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
