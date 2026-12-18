-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteHomogeneousIdentification
public import TiltedIsing.Impl.RG.JetKernelScaledAnalytic
import Mathlib.Tactic

/-! # The concrete canonical branching power series

Theorem 5.17 [`thm:conditional-renormalized-trees`]. Every coefficient below is the
normally convergent sum of the actual canonical contraction data,
including factorial normalization and trimming into the next chart.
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
  (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
  (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
  (cR : ℝ) (hcR : 0 ≤ cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

/-- The arity n+2 coefficient of the actual trimmed branching series. -/
@[expose] noncomputable def JetKernelTreeShellControl.branchingCoefficients (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (n + 2) => JetKernelFiniteInputSpace p Q)
      (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)) :=
  S.homogeneousContinuous Q hκ D k hd (r := n + 1) (by omega)
    ε ζ hε hζ hreserve cR hcR htrim

/-- The actual coefficient has the homogeneous bound. -/
theorem JetKernelTreeShellControl.branchingCoefficients_norm_le (n : ℕ) :
    ‖S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim n‖ ≤
      cR * jetKernelOneStepMajorant n (c₁ / cΓ) 1 := by
  have hb := S.homogeneousContinuous_norm_le Q hκ D k hd (r := n + 1) (by omega)
    ε ζ hε hζ hreserve cR hcR htrim
  have he : jetKernelDatumConstant (n + 1) c₁ cΓ =
      jetKernelOneStepMajorant n (c₁ / cΓ) 1 := by
    rw [jetKernelOneStepMajorant_eq]
    simp only [jetKernelDatumConstant, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      one_pow, mul_one, inv_pow, one_div]
    ring
  exact hb.trans_eq (congrArg (fun x => cR * x) he)

/-- The concrete branching map has its full Banach-valued power series. -/
theorem JetKernelTreeShellControl.branching_hasFPowerSeriesOnBall :
    let B := S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
    HasFPowerSeriesOnBall (fun x => ∑' n, B n (fun _ => x))
      (jetKernelBranchingFormalSeries B) 0 (ENNReal.ofReal (c₁ / cΓ)⁻¹) := by
  dsimp only
  let B := S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
  have hf := jetKernelNonlinear_hasFPowerSeriesOnBall_of_scaled_operatorBounds
    (jetKernelBranchingFormalSeries B) (c₁ / cΓ) cR (div_pos S.line_pos S.gram_pos)
    hcR rfl rfl (S.branchingCoefficients_norm_le Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim)
  exact hf.congr (fun x _ => jetKernelBranchingFormalSeries_sum B x)

/-- The derivative of the actual concrete branching map obeys the marked
bound, with the trimming constant paid once. -/
theorem JetKernelTreeShellControl.branching_hasFDerivAt
    (hcRpos : 0 < cR) (V : JetKernelFiniteInputSpace p Q)
    (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    let B := S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
    ∃ L : JetKernelFiniteInputSpace p Q →L[ℂ]
      JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q),
      HasFDerivAt (fun x => ∑' n, B n (fun _ => x)) L V ∧
      ‖L‖ ≤ cR * (4 * (c₁ / cΓ) * ‖V‖) := by
  dsimp only
  exact jetKernelBranching_hasFDerivAt_of_scaled_operatorBounds _ (c₁ / cΓ) cR
    (div_pos S.line_pos S.gram_pos) hcRpos
    (S.branchingCoefficients_norm_le Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim) V hsmall

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `JetKernelTreeShellControl.branchingCoefficients`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.branchingCoefficients (n: ℕ):
 ContinuousMultilinearMap ℂ (fun _ : Fin (n + 2) => JetKernelFiniteInputSpace p Q)
 (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.branchingCoefficients_norm_le`

```lean
theorem JetKernelTreeShellControl.branchingCoefficients_norm_le (n: ℕ):
 ‖S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim n‖ ≤
 cR * jetKernelOneStepMajorant n (c₁ / cΓ) 1
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.branching_hasFPowerSeriesOnBall`

```lean
theorem JetKernelTreeShellControl.branching_hasFPowerSeriesOnBall:
 let B := S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
 HasFPowerSeriesOnBall (fun x => ∑' n, B n (fun _ => x))
 (jetKernelBranchingFormalSeries B) 0 (ENNReal.ofReal (c₁ / cΓ)⁻¹)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.branching_hasFDerivAt`

```lean
theorem JetKernelTreeShellControl.branching_hasFDerivAt
 (hcRpos: 0 < cR) (V: JetKernelFiniteInputSpace p Q)
 (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 let B := S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
 ∃ L: JetKernelFiniteInputSpace p Q →L[ℂ]
 JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q),
 HasFDerivAt (fun x => ∑' n, B n (fun _ => x)) L V ∧
 ‖L‖ ≤ cR * (4 * (c₁ / cΓ) * ‖V‖)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
