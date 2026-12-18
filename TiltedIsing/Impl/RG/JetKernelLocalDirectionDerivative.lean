-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointHistoryStep
public import TiltedIsing.Impl.RG.JetKernelCanonicalLocal
import Mathlib.Tactic

/-! # The sharp derivative in a local endpoint direction

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The contracted unary
self map annihilates the actual local embedding before norms. Therefore
only the branching derivative contributes, and its bound contains
`4 cR λ N(V)` with no unary constant. The uncontracted local carry
is removed separately by the exact trimming identity.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
  (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
  (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
  (cR : ℝ) (hcR : 0 ≤ cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

/-- Self-contraction of a local direction is removed exactly, with its sign. -/
theorem JetKernelTreeShellControl.selfLinear_localInput_eq_zero (M : JetFlowLocalVector) :
    S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim (jetKernelLocalInput p Q M) = 0 := by
  apply Subtype.ext
  rw [S.selfLinear_kernel Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim]
  exact jetCanonicalSelfPart_trim_localize (fun _ => g) 0 Q.s (jetFlowLocalDecode M) ζ D k

/-- The exact local-direction estimate, with the self term absent. -/
theorem JetKernelTreeShellControl.nonlinear_fderiv_localInput_norm_le
    (hcRpos : 0 < cR) (V : JetKernelFiniteInputSpace p Q)
    (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) (M : JetFlowLocalVector) :
    ‖fderiv ℂ (S.nonlinearMap Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim) V
      (jetKernelLocalInput p Q M)‖ ≤
      cR * (4 * (c₁ / cΓ) * ‖V‖) * ‖jetKernelLocalInput p Q M‖ := by
  obtain ⟨L, hL, hb⟩ := S.branching_hasFDerivAt Q hκ D k hd ε ζ hε hζ hreserve
    cR hcR htrim hcRpos V hsmall
  let T := S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
  have hD : HasFDerivAt (S.nonlinearMap Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim)
      (T + L) V := T.hasFDerivAt.add hL
  rw [hD.fderiv, ContinuousLinearMap.add_apply,
    S.selfLinear_localInput_eq_zero Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim M, zero_add]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `JetKernelTreeShellControl.selfLinear_localInput_eq_zero`

```lean
theorem JetKernelTreeShellControl.selfLinear_localInput_eq_zero (M: JetFlowLocalVector):
 S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim (jetKernelLocalInput p Q M) = 0
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.nonlinear_fderiv_localInput_norm_le`

```lean
theorem JetKernelTreeShellControl.nonlinear_fderiv_localInput_norm_le
 (hcRpos: 0 < cR) (V: JetKernelFiniteInputSpace p Q)
 (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1) (M: JetFlowLocalVector):
 ‖fderiv ℂ (S.nonlinearMap Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim) V
 (jetKernelLocalInput p Q M)‖ ≤
 cR * (4 * (c₁ / cΓ) * ‖V‖) * ‖jetKernelLocalInput p Q M‖
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
