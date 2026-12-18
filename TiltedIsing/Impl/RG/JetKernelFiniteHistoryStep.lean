-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryMaps
import Mathlib.Tactic

/-! # One-scale semantics and analyticity of the named history step

The canonical recursion and Theorem 5.17 [`thm:conditional-renormalized-trees`]. Naming this scale
map keeps the finite-composition proofs independent of its implementation.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))

set_option backward.isDefEq.respectTransparency false in
/-- The named half-scale step has the exact canonical kernel semantics. -/
theorem jetKernelFiniteHistoryStepCore_kernel (h : ℕ) (hj : h ≤ j)
    (y : (JetKernelTreeFlowSpace p C D h × JetFlowLocalVector) × ℂ)
    (hζ : ‖H.normalization h + y.2 - 1‖ < 1 / 96)
    (hsmall : (C.c₁ / C.cΓ) *
      ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h) y.1‖ ≤ 1) :
    (jetKernelFiniteHistoryStepCore C g D H j S hd htrim h hj y).val =
      ((((jetKernelCanonicalIntegration (fun _ => g h)).integration h
        ((JetKernel.localize p (infraredScale D h) (jetFlowLocalDecode y.1.2)).add y.1.1.val)).normalize
          (H.normalization h + y.2)).trim D (h + 1)) := by
  exact (S h hj).jointHistoryStep_kernel (jetKernelTreeFlowNormParameters C D h) C.κ_pos
    D h (hd h hj) C.gram_reserve C.cR
    (by unfold JetFlowConstants.cR; positivity [C.cS_pos, C.mom₁_pos])
    (by intro K; simpa only [jetKernelTreeFlowNormParameters, infraredScale_succ]
          using htrim h hj K) (H.normalization h) y.1.1 y.1.2 y.2 hζ hsmall

set_option backward.isDefEq.respectTransparency false in
/-- The named adjacent-scale step is analytic on its actual joint
normalization and full-input domain. -/
theorem jetKernelFiniteHistoryStep_analyticAt (h : ℕ) (hj : h ≤ j)
    (y : (JetKernelTreeFlowSpace p C D h × JetFlowLocalVector) × ℂ)
    (hζ : ‖H.normalization h + y.2 - 1‖ < 1 / 96)
    (hsmall : ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h) y.1‖ <
      (C.c₁ / C.cΓ)⁻¹) :
    AnalyticAt ℂ (jetKernelFiniteHistoryStep C g D H j S hd htrim h hj) y := by
  have ha := (S h hj).jointHistoryStep_analyticAt (jetKernelTreeFlowNormParameters C D h) C.κ_pos
    D (h + 1) (hd h hj) C.gram_reserve C.cR
    (by unfold JetFlowConstants.cR; positivity [C.cS_pos, C.mom₁_pos])
    (by intro K; simpa only [jetKernelTreeFlowNormParameters, infraredScale_succ]
          using htrim h hj K) (H.normalization h) y.1.1 y.1.2 y.2 hζ hsmall
  exact ((jetKernelNextScaleIsometry p C D h).toContinuousLinearMap.analyticAt _).comp_of_eq ha rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelFiniteHistoryStepCore_kernel`

```lean
theorem jetKernelFiniteHistoryStepCore_kernel (h: ℕ) (hj: h ≤ j)
 (y: (JetKernelTreeFlowSpace p C D h × JetFlowLocalVector) × ℂ)
 (hζ : ‖H.normalization h + y.2 - 1‖ < 1 / 96)
 (hsmall: (C.c₁ / C.cΓ) *
 ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h) y.1‖ ≤ 1):
 (jetKernelFiniteHistoryStepCore C g D H j S hd htrim h hj y).val =
 ((((jetKernelCanonicalIntegration (fun _ => g h)).integration h
 ((JetKernel.localize p (infraredScale D h) (jetFlowLocalDecode y.1.2)).add y.1.1.val)).normalize
 (H.normalization h + y.2)).trim D (h + 1))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryStep_analyticAt`

```lean
theorem jetKernelFiniteHistoryStep_analyticAt (h: ℕ) (hj: h ≤ j)
 (y: (JetKernelTreeFlowSpace p C D h × JetFlowLocalVector) × ℂ)
 (hζ : ‖H.normalization h + y.2 - 1‖ < 1 / 96)
 (hsmall: ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h) y.1‖ <
 (C.c₁ / C.cΓ)⁻¹):
 AnalyticAt ℂ (jetKernelFiniteHistoryStep C g D H j S hd htrim h hj) y
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
