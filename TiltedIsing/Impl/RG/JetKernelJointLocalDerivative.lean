-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointIrrelevantDerivative
public import TiltedIsing.Impl.RG.JetKernelLocalDirectionDerivative
import Mathlib.Tactic

/-! # Sharp local directions of the joint step

 The carry is independent of the local
coordinates and local self-contractions cancel before the norm.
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
/-- Restricting the joint derivative to a local endpoint direction leaves
only the branching derivative, with its sharp small-input factor. -/
theorem JetKernelTreeShellControl.jointHistoryStep_fderiv_local_norm_le
    (ζ η : ℂ) (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hr : (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector)
    (hsmall : (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ < 1)
    (M : JetFlowLocalVector) :
    ‖fderiv ℂ (S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ)
      ((I, l), η) ((0, M), 0)‖ ≤
        cR * (4 * (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖) *
          ‖jetKernelLocalInput p Q M‖ := by
  let F := S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ
  let V := jetKernelFlowInputChart p Q (I, l)
  let N := S.nonlinearMap Q hκ D k hd (1 / 96) (ζ + η) (by norm_num) hζ.le hr cR hcR.le htrim
  let f := fun m : JetFlowLocalVector => F ((I, m), η)
  let b := fun m : JetFlowLocalVector =>
    jetKernelFixedCarry p Q hκ.le (ζ + η) hζ.le I +
      N (jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q m)
  have hc : ContinuousAt (fun m : JetFlowLocalVector =>
      (c₁ / cΓ) * ‖jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q m‖) l := by fun_prop
  have he : f =ᶠ[𝓝 l] b := by
    filter_upwards [hc.eventually_lt_const hsmall] with m hm
    exact S.jointHistoryStep_eq_fixed Q hκ D k hd hgram cR hcR htrim ζ η hζ hr I m hm.le
  obtain ⟨L, hL, hb⟩ := S.nonlinear_hasFDerivAt Q hκ D k hd (1 / 96)
    (ζ + η) (by norm_num) hζ.le hr cR hcR.le htrim hcR V hsmall.le
  have hinV : HasFDerivAt (fun m : JetFlowLocalVector =>
      jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q m)
      (jetKernelLocalInput p Q) l :=
    (jetKernelLocalInput p Q).hasFDerivAt.const_add _
  have hbf := (hL.comp l hinV).const_add (jetKernelFixedCarry p Q hκ.le (ζ + η) hζ.le I)
  have hf : HasFDerivAt f (L.comp (jetKernelLocalInput p Q)) l :=
    hbf.congr_of_eventuallyEq he
  have hV : ‖V‖ < (c₁ / cΓ)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ (div_pos S.line_pos S.gram_pos)).mpr (by nlinarith only [hsmall])
  have hfull := S.jointHistoryStep_hasFDerivAt Q hκ D k hd hgram cR hcR.le htrim ζ I l η hζ hV
  let T : JetFlowLocalVector →L[ℂ] (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ :=
    ((0 : JetFlowLocalVector →L[ℂ] JetKernelTreeFiniteSpace p Q).prod (ContinuousLinearMap.id ℂ _)).prod 0
  have hin : HasFDerivAt (fun m : JetFlowLocalVector => ((I, m), η)) T l :=
    ((hasFDerivAt_const I l).prodMk (hasFDerivAt_id l)).prodMk (hasFDerivAt_const η l)
  have hcomp := hfull.comp l hin
  have hdEq := congrArg (fun A : JetFlowLocalVector →L[ℂ]
      JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) => A M) (hcomp.unique hf)
  change fderiv ℂ F ((I, l), η) ((0, M), 0) = L (jetKernelLocalInput p Q M) at hdEq
  rw [hdEq, ← hL.fderiv]
  exact S.nonlinear_fderiv_localInput_norm_le Q hκ D k hd (1 / 96) (ζ + η)
    (by norm_num) hζ.le hr cR hcR.le htrim hcR V hsmall.le M

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernelTreeShellControl.jointHistoryStep_fderiv_local_norm_le`

```lean
theorem JetKernelTreeShellControl.jointHistoryStep_fderiv_local_norm_le
 (ζ η : ℂ) (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hr: (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
 (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector)
 (hsmall: (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ < 1)
 (M: JetFlowLocalVector):
 ‖fderiv ℂ (S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ)
 ((I, l), η) ((0, M), 0)‖ ≤
 cR * (4 * (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖) *
 ‖jetKernelLocalInput p Q M‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
