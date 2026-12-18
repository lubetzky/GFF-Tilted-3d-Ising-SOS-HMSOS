-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteSelf
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! # Concrete nonlinear one-step map in the Banach charts

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The contracted linear self part
and the normally convergent branching part are assembled from the
actual canonical contraction data, with normalization and trimming.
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

/-- The unary continuous self series, as a continuous linear map. -/
@[expose] noncomputable def JetKernelTreeShellControl.selfLinear :
    JetKernelFiniteInputSpace p Q →L[ℂ] JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) :=
  (ContinuousMultilinearMap.ofSubsingleton ℂ _ _ (0 : Fin 1)).symm
    (S.selfContinuous Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim)

/-- Exact operator bound for the complete contracted self map. -/
theorem JetKernelTreeShellControl.selfLinear_norm_le :
    ‖S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim‖ ≤
      cR * jetKernelSelfConstant cΓ Q.ρ := by
  have hC : 0 ≤ cR * jetKernelSelfConstant cΓ Q.ρ := by
    unfold jetKernelSelfConstant
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro V
  have hb := jetKernelDatumSum_norm_le_of_normBound
    (S.selfDatumContinuous Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim)
    (cR * jetKernelSelfConstant cΓ Q.ρ) hC
    (S.selfDatumContinuous_sum_norm_le Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim)
    (fun _ : Fin 1 => V)
  simpa only [JetKernelTreeShellControl.selfLinear,
    ContinuousMultilinearMap.ofSubsingleton_symm_apply_apply,
    JetKernelTreeShellControl.selfContinuous, jetKernelDatumSumContinuous_of_normBound,
    MultilinearMap.coe_mkContinuous, Fin.prod_univ_one] using hb

/-- The concrete contracted nonlinear map; the no-contraction carry is separate. -/
@[expose] noncomputable def JetKernelTreeShellControl.nonlinearMap
    (V : JetKernelFiniteInputSpace p Q) :
    JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) :=
  S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim V +
    ∑' n, S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim n (fun _ => V)

/-- The concrete nonlinear map has a Banach-valued power series on the
small-activity ball; its coefficients are the actual multilinear datum sums. -/
theorem JetKernelTreeShellControl.nonlinear_hasFPowerSeriesOnBall :
    let L := S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
    let B := S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
    HasFPowerSeriesOnBall (S.nonlinearMap Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim)
      (L.fpowerSeries 0 + jetKernelBranchingFormalSeries B) 0 (ENNReal.ofReal (c₁ / cΓ)⁻¹) := by
  dsimp only
  have hr : 0 < ENNReal.ofReal (c₁ / cΓ)⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr (div_pos S.line_pos S.gram_pos))
  exact (((S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim).hasFPowerSeriesOnBall 0).mono
    hr le_top).add (S.branching_hasFPowerSeriesOnBall Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim)

/-- The concrete nonlinear map is Fréchet differentiable with the full
self-plus-branching bound. -/
theorem JetKernelTreeShellControl.nonlinear_hasFDerivAt
    (hcRpos : 0 < cR) (V : JetKernelFiniteInputSpace p Q)
    (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    ∃ L : JetKernelFiniteInputSpace p Q →L[ℂ]
      JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q),
      HasFDerivAt (S.nonlinearMap Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim) L V ∧
      ‖L‖ ≤ cR * (jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) * ‖V‖) := by
  obtain ⟨L, hL, hb⟩ := S.branching_hasFDerivAt Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim hcRpos V hsmall
  let T := S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
  refine ⟨T + L, T.hasFDerivAt.add hL, ?_⟩
  calc
    ‖T + L‖ ≤ ‖T‖ + ‖L‖ := norm_add_le _ _
    _ ≤ cR * jetKernelSelfConstant cΓ Q.ρ + cR * (4 * (c₁ / cΓ) * ‖V‖) :=
      add_le_add (S.selfLinear_norm_le Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim) hb
    _ = _ := by ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `JetKernelTreeShellControl.selfLinear`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.selfLinear:
 JetKernelFiniteInputSpace p Q →L[ℂ] JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.selfLinear_norm_le`

```lean
theorem JetKernelTreeShellControl.selfLinear_norm_le:
 ‖S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim‖ ≤
 cR * jetKernelSelfConstant cΓ Q.ρ
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.nonlinearMap`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.nonlinearMap
 (V: JetKernelFiniteInputSpace p Q):
 JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.nonlinear_hasFPowerSeriesOnBall`

```lean
theorem JetKernelTreeShellControl.nonlinear_hasFPowerSeriesOnBall:
 let L := S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
 let B := S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
 HasFPowerSeriesOnBall (S.nonlinearMap Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim)
 (L.fpowerSeries 0 + jetKernelBranchingFormalSeries B) 0 (ENNReal.ofReal (c₁ / cΓ)⁻¹)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.nonlinear_hasFDerivAt`

```lean
theorem JetKernelTreeShellControl.nonlinear_hasFDerivAt
 (hcRpos: 0 < cR) (V: JetKernelFiniteInputSpace p Q)
 (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 ∃ L: JetKernelFiniteInputSpace p Q →L[ℂ]
 JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q),
 HasFDerivAt (S.nonlinearMap Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim) L V ∧
 ‖L‖ ≤ cR * (jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) * ‖V‖)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
