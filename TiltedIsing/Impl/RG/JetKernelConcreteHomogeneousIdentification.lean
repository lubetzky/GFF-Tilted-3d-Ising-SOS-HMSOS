-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteHomogeneous
public import TiltedIsing.Impl.RG.JetKernelChartEvaluation
import Mathlib.Tactic

/-! # Operator bounds and signed identification of homogeneous maps

Theorem 5.17 [`thm:conditional-renormalized-trees`]. These identities connect the actual
continuous multilinear maps to the signed canonical kernel series.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
  {r : ℕ} (hr : 1 ≤ r) (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
  (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
  (cR : ℝ) (hcR : 0 ≤ cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

/-- A bound on the operator norm of the complete homogeneous map. -/
theorem JetKernelTreeShellControl.homogeneousContinuous_norm_le :
    ‖S.homogeneousContinuous Q hκ D k hd hr ε ζ hε hζ hreserve cR hcR htrim‖ ≤
      cR * jetKernelDatumConstant r c₁ cΓ := by
  apply ContinuousMultilinearMap.opNorm_le_bound
  · unfold jetKernelDatumConstant
    have := S.line_pos
    have := S.gram_pos
    positivity
  · intro v
    exact jetKernelDatumSum_norm_le_of_normBound _ _ (by
      unfold jetKernelDatumConstant
      have := S.line_pos
      have := S.gram_pos
      positivity)
      (S.vertexContinuous_sum_norm_le Q hκ D k hd hr ε ζ hε hζ hreserve cR hcR htrim) v

/-- The homogeneous map equals the full signed datum sum coefficientwise. -/
theorem JetKernelTreeShellControl.homogeneousContinuous_kernel
    (v : Fin (r + 1) → JetKernelFiniteInputSpace p Q) :
    (S.homogeneousContinuous Q hκ D k hd hr ε ζ hε hζ hreserve cR hcR htrim v).val =
      JetKernel.tsum (fun d : JetKernelOneStepColorDatum (r + 1) =>
        (((JetKernel.oneStepColorContraction g (r + 1) d (fun i => (v i).val)).smul
          ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ).trim D k) := by
  let T := fun d => S.vertexContinuous Q hκ D k hd hr d ε ζ hε hζ hreserve cR hcR htrim
  have hs := jetKernelDatum_summable_of_sum_norm_le T
    (cR * jetKernelDatumConstant r c₁ cΓ)
    (S.vertexContinuous_sum_norm_le Q hκ D k hd hr ε ζ hε hζ hreserve cR hcR htrim) v
  change (∑' d, T d v).val = _
  rw [jetKernelChart_tsum_kernel (jetKernelHalfNormParameters Q) _ hs]
  rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `JetKernelTreeShellControl.homogeneousContinuous_norm_le`

```lean
theorem JetKernelTreeShellControl.homogeneousContinuous_norm_le:
 ‖S.homogeneousContinuous Q hκ D k hd hr ε ζ hε hζ hreserve cR hcR htrim‖ ≤
 cR * jetKernelDatumConstant r c₁ cΓ
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.homogeneousContinuous_kernel`

```lean
theorem JetKernelTreeShellControl.homogeneousContinuous_kernel
 (v: Fin (r + 1) → JetKernelFiniteInputSpace p Q):
 (S.homogeneousContinuous Q hκ D k hd hr ε ζ hε hζ hreserve cR hcR htrim v).val =
 JetKernel.tsum (fun d: JetKernelOneStepColorDatum (r + 1) =>
 (((JetKernel.oneStepColorContraction g (r + 1) d (fun i => (v i).val)).smul
 ((Nat.factorial (r + 1): ℂ)⁻¹)).normalize ζ).trim D k)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
