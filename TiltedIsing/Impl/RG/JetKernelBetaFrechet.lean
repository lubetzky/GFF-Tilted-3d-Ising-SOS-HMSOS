-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelUntrimmedNonlinear
import Mathlib.Tactic

/-! # The concrete beta-readout derivative

Theorem 5.17 [`thm:conditional-renormalized-trees`]. Readout is applied to the
complete untrimmed contracted output. The differentiated branching series retains the factor 4 lambda.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
  (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
  (CL : ℝ) (hCL : 0 ≤ CL)
  (hbound : ∀ K : JetKernel p, K.FiniteAt Q.κ Q.ρ (Q.s / 2) →
    ENNReal.ofReal ((K.localReadout (Q.s / 2)).magnitude : ℝ) ≤
      ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ (Q.s / 2))

/-- Actual contracted readout as a Banach-valued map of the full input. -/
@[expose] noncomputable def JetKernelTreeShellControl.betaReadoutMap
    (V : JetKernelFiniteInputSpace p Q) : JetFlowLocalVector :=
  jetKernelReadoutContinuous p (jetKernelHalfNormParameters Q) hκ CL hCL hbound
    (S.untrimmedNonlinearMap Q hκ.le ε ζ hε hζ hreserve V)

/-- The readout's Fréchet derivative obeys the full unary-plus-branching bound. -/
theorem JetKernelTreeShellControl.betaReadoutMap_hasFDerivAt
    (V : JetKernelFiniteInputSpace p Q) (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    ∃ L : JetKernelFiniteInputSpace p Q →L[ℂ] JetFlowLocalVector,
      HasFDerivAt (S.betaReadoutMap Q hκ ε ζ hε hζ hreserve CL hCL hbound) L V ∧
      ‖L‖ ≤ CL * Q.ρ⁻¹ ^ 2 * (jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) * ‖V‖) := by
  obtain ⟨L, hL, hb⟩ := S.untrimmedNonlinear_hasFDerivAt Q hκ.le ε ζ hε hζ hreserve V hsmall
  let T := jetKernelReadoutContinuous p (jetKernelHalfNormParameters Q) hκ CL hCL hbound
  refine ⟨T.comp L, T.hasFDerivAt.comp V hL, ?_⟩
  have hT : ‖T‖ ≤ CL * Q.ρ⁻¹ ^ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro K
    exact jetKernelReadoutLinear_bound p (jetKernelHalfNormParameters Q) hκ CL hbound hCL K
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hT hb (norm_nonneg _) (by positivity))

/-- The continuous beta map retains exactly the canonical contracted readout. -/
theorem JetKernelTreeShellControl.betaReadoutMap_eq
    (V : JetKernelFiniteInputSpace p Q) (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    S.betaReadoutMap Q hκ ε ζ hε hζ hreserve CL hCL hbound V =
      jetFlowLocalEncode
        (((((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ).add
          (((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V.val).normalize ζ)).localReadout (Q.s / 2)) := by
  change jetFlowLocalEncode
    ((S.untrimmedNonlinearMap Q hκ.le ε ζ hε hζ hreserve V).val.localReadout (Q.s / 2)) = _
  rw [S.untrimmedNonlinearMap_kernel Q hκ.le ε ζ hε hζ hreserve V hsmall]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `JetKernelTreeShellControl.betaReadoutMap`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.betaReadoutMap
 (V: JetKernelFiniteInputSpace p Q): JetFlowLocalVector
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.betaReadoutMap_hasFDerivAt`

```lean
theorem JetKernelTreeShellControl.betaReadoutMap_hasFDerivAt
 (V: JetKernelFiniteInputSpace p Q) (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 ∃ L: JetKernelFiniteInputSpace p Q →L[ℂ] JetFlowLocalVector,
 HasFDerivAt (S.betaReadoutMap Q hκ ε ζ hε hζ hreserve CL hCL hbound) L V ∧
 ‖L‖ ≤ CL * Q.ρ⁻¹ ^ 2 * (jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) * ‖V‖)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.betaReadoutMap_eq`

```lean
theorem JetKernelTreeShellControl.betaReadoutMap_eq
 (V: JetKernelFiniteInputSpace p Q) (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 S.betaReadoutMap Q hκ ε ζ hε hζ hreserve CL hCL hbound V =
 jetFlowLocalEncode
 (((((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ).add
 (((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V.val).normalize ζ)).localReadout (Q.s / 2))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
