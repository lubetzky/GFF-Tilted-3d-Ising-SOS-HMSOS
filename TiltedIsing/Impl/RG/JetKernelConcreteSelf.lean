-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteBranchingAnalytic
public import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic

/-! # Continuous linear realization of the actual contracted self part

The no-contraction carry is excluded by the canonical
self index. All sums below are the actual signed normalized datum sums.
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

/-- The linear self bound. -/
@[expose] noncomputable def jetKernelSelfConstant (cΓ ρ : ℝ) : ℝ :=
  4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2

include ε hε hζ hreserve in
/-- Every self datum obeys the full self-family pretrim estimate. -/
theorem JetKernelTreeShellControl.selfNormalized_pretrim_le
    (z : JetKernelOneStepCanonicalSelfIndex)
    (v : Fin 1 → JetKernelFiniteInputSpace p Q) :
    (S.vertexNormalized Q z.datum ζ v).pretrimNorm Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal (jetKernelSelfConstant cΓ Q.ρ) * ∏ i, ENNReal.ofReal ‖v i‖ := by
  have hA := ((S.oneStepEstimate Q.ρ ε ζ Q.rho_pos hε) hζ hreserve).2 (v 0).val
  have hb := (ENNReal.le_tsum (f := fun z : JetKernelOneStepCanonicalSelfIndex =>
    ((JetKernel.oneStepCanonicalSelf g z (v 0).val).normalize ζ).pretrimNorm Q.κ Q.ρ Q.s) z).trans hA
  have hv : v = fun _ => v 0 := by
    funext i
    rw [Fin.eq_zero i]
  rw [hv, S.vertexNormalized_unary_apply Q z.datum ζ (v 0)]
  change ((JetKernel.oneStepCanonicalSelf g z (v 0).val).normalize ζ).pretrimNorm Q.κ Q.ρ Q.s ≤ _
  simpa only [Fin.prod_univ_one, jetKernelSelfConstant,
    jetKernelFiniteInputSpace_norm_eq] using hb

/-- Each contracted one-input datum is a genuine continuous unary multilinear map. -/
@[expose] noncomputable def JetKernelTreeShellControl.selfDatumContinuous
    (z : JetKernelOneStepCanonicalSelfIndex) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 1 => JetKernelFiniteInputSpace p Q)
      (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)) :=
  jetKernelTrimmedContinuous_of_pretrimBound Q hκ D k hd (S.vertexNormalized Q z.datum ζ)
    (jetKernelSelfConstant cΓ Q.ρ) cR (by
      unfold jetKernelSelfConstant
      have hh := jetKernelOneStep_le_self_constant 0
      norm_num at hh
      positivity) hcR
    (S.selfNormalized_pretrim_le Q ε ζ hε hζ hreserve z) htrim

/-- Absolute mass of the complete self family in the genuine output chart. -/
theorem JetKernelTreeShellControl.selfDatumContinuous_sum_norm_le
    (v : Fin 1 → JetKernelFiniteInputSpace p Q) :
    (∑' z, ENNReal.ofReal ‖S.selfDatumContinuous Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim z v‖) ≤
      ENNReal.ofReal (cR * jetKernelSelfConstant cΓ Q.ρ * ∏ i, ‖v i‖) := by
  have hv : v = fun _ => v 0 := by
    funext i; rw [Fin.eq_zero i]
  rw [hv]
  simp only [Fin.prod_univ_one]
  let V := v 0
  let T := fun z => S.selfDatumContinuous Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim z
  have hn (z : JetKernelOneStepCanonicalSelfIndex) : ENNReal.ofReal ‖T z (fun _ => V)‖ ≤
      ENNReal.ofReal cR * ((JetKernel.oneStepCanonicalSelf g z V.val).normalize ζ).pretrimNorm Q.κ Q.ρ Q.s := by
    rw [← (jetKernelTreeNormedChart p (jetKernelHalfNormParameters Q)).norm_eq (T z (fun _ => V))]
    change ((S.vertexNormalized Q z.datum ζ (fun _ => V)).trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤ _
    rw [S.vertexNormalized_unary_apply Q z.datum ζ V]
    exact htrim ((JetKernel.oneStepCanonicalSelf g z V.val).normalize ζ)
  have hA := ((S.oneStepEstimate Q.ρ ε ζ Q.rho_pos hε) hζ hreserve).2 (v 0).val
  calc
    _ ≤ ∑' z, ENNReal.ofReal cR *
        ((JetKernel.oneStepCanonicalSelf g z (v 0).val).normalize ζ).pretrimNorm Q.κ Q.ρ Q.s :=
      ENNReal.tsum_le_tsum hn
    _ = _ := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal cR * (ENNReal.ofReal (jetKernelSelfConstant cΓ Q.ρ) *
        ENNReal.ofReal ‖v 0‖) := by
      exact mul_le_mul' le_rfl (by simpa only [jetKernelSelfConstant,
        jetKernelFiniteInputSpace_norm_eq] using hA)
    _ = _ := by
      have hC : 0 ≤ cR * jetKernelSelfConstant cΓ Q.ρ := by
        unfold jetKernelSelfConstant
        have hh := jetKernelOneStep_le_self_constant 0
        norm_num at hh
        positivity
      rw [← mul_assoc, ← ENNReal.ofReal_mul hcR, ← ENNReal.ofReal_mul hC]

/-- The normally convergent complete contracted self part. -/
@[expose] noncomputable def JetKernelTreeShellControl.selfContinuous :
    ContinuousMultilinearMap ℂ (fun _ : Fin 1 => JetKernelFiniteInputSpace p Q)
      (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)) :=
  jetKernelDatumSumContinuous_of_normBound
    (S.selfDatumContinuous Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim)
    (cR * jetKernelSelfConstant cΓ Q.ρ) (by
      unfold jetKernelSelfConstant
      have hh := jetKernelOneStep_le_self_constant 0
      norm_num at hh
      positivity)
    (S.selfDatumContinuous_sum_norm_le Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `jetKernelSelfConstant`

```lean
@[expose] noncomputable def jetKernelSelfConstant (cΓ ρ : ℝ): ℝ
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.selfNormalized_pretrim_le`

```lean
theorem JetKernelTreeShellControl.selfNormalized_pretrim_le
 (z: JetKernelOneStepCanonicalSelfIndex)
 (v: Fin 1 → JetKernelFiniteInputSpace p Q):
 (S.vertexNormalized Q z.datum ζ v).pretrimNorm Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal (jetKernelSelfConstant cΓ Q.ρ) * ∏ i, ENNReal.ofReal ‖v i‖
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.selfDatumContinuous`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.selfDatumContinuous
 (z: JetKernelOneStepCanonicalSelfIndex):
 ContinuousMultilinearMap ℂ (fun _ : Fin 1 => JetKernelFiniteInputSpace p Q)
 (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.selfDatumContinuous_sum_norm_le`

```lean
theorem JetKernelTreeShellControl.selfDatumContinuous_sum_norm_le
 (v: Fin 1 → JetKernelFiniteInputSpace p Q):
 (∑' z, ENNReal.ofReal ‖S.selfDatumContinuous Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim z v‖) ≤
 ENNReal.ofReal (cR * jetKernelSelfConstant cΓ Q.ρ * ∏ i, ‖v i‖)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.selfContinuous`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.selfContinuous:
 ContinuousMultilinearMap ℂ (fun _ : Fin 1 => JetKernelFiniteInputSpace p Q)
 (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
