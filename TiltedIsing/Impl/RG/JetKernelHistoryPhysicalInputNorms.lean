-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelHistorySharpLocal
import Mathlib.Tactic

/-! # Actual flow-input norms in the derivative estimates

 These equalities retain the source full
input norm and local-direction norm, without replacing them by radii.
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

include bounds

/-- The stage norm is the actual source full flow-input norm. -/
theorem jetKernelHistoryStagePoint_input_norm_eq
    (V₀ : JetKernel p) (I₀ : JetKernelTreeFlowSpace p C D 0)
    (hI₀ : I₀.val = V₀.trim D 0) (hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
    (h : ℕ) (hh : h ≤ j) :
    ENNReal.ofReal ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h)
      (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1‖ =
        ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).normAt C.κ C.ρ (infraredScale D h) := by
  let Q := jetKernelTreeFlowNormParameters C D h
  let I := jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) (I₀, 0)
  have hctl := jetKernelFiniteHistoryMap_admissible_point C bounds g D H j S hd htrim I₀ hI hlocal hζ
  have hi : I.val = (jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ h := by
    rw [show I.val = _ from (hctl.2 h (by omega)).1, hI₀, jetFlowFrom_eq_irrelevantFlowWithSampling]
  have he : (jetKernelFlowInputChart p Q (I, jetFlowLocalEncode (H.localCoefficients h))).val =
      (jetKernelCanonicalIntegration g).flowInput D H V₀ h := by
    rw [jetKernelFlowInputChart_kernel, hi]
    change _ = (JetKernel.localize p (infraredScale D h) (H.localCoefficients h)).add _
    apply JetKernel.ext_value
    funext n a z
    exact add_comm _ _
  change ENNReal.ofReal ‖jetKernelFlowInputChart p Q (I, jetFlowLocalEncode (H.localCoefficients h))‖ = _
  rw [← jetKernelFiniteInputSpace_norm_eq Q, he]
  rfl

omit bounds in
/-- The local-direction chart norm is exactly the actual localized
kernel norm appearing at the same scale. -/
theorem jetKernelLocalInput_norm_eq (M : JetFlowLocalVector) (h : ℕ) :
    ENNReal.ofReal ‖jetKernelLocalInput p (jetKernelTreeFlowNormParameters C D h) M‖ =
      (JetKernel.localize p (infraredScale D h) (jetFlowLocalDecode M)).normAt
        C.κ C.ρ (infraredScale D h) := by
  rw [← jetKernelFiniteInputSpace_norm_eq]
  rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelHistoryStagePoint_input_norm_eq`

```lean
theorem jetKernelHistoryStagePoint_input_norm_eq
 (V₀ : JetKernel p) (I₀ : JetKernelTreeFlowSpace p C D 0)
 (hI₀ : I₀.val = V₀.trim D 0) (hI: ‖I₀‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
 (h: ℕ) (hh: h ≤ j):
 ENNReal.ofReal ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D h)
 (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ h hh).1‖ =
 ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).normAt C.κ C.ρ (infraredScale D h)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelLocalInput_norm_eq`

```lean
theorem jetKernelLocalInput_norm_eq (M: JetFlowLocalVector) (h: ℕ):
 ENNReal.ofReal ‖jetKernelLocalInput p (jetKernelTreeFlowNormParameters C D h) M‖ =
 (JetKernel.localize p (infraredScale D h) (jetFlowLocalDecode M)).normAt
 C.κ C.ρ (infraredScale D h)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
