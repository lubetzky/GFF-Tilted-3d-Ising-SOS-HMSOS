-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHomogeneousSum
import Mathlib.Tactic

/-! # Homogeneous operators obtained from all canonical data

Theorem 5.17 [`thm:conditional-renormalized-trees`].
The datum sum is normally convergent on every bounded product of
finite input spaces. Its sum is an actual continuous multilinear map.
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

/-- The complete datum family has the normally summable mass
in the genuine output chart, including the trimming constant. -/
theorem JetKernelTreeShellControl.vertexContinuous_sum_norm_le
    (v : Fin (r + 1) → JetKernelFiniteInputSpace p Q) :
    (∑' d, ENNReal.ofReal
      ‖S.vertexContinuous Q hκ D k hd hr d ε ζ hε hζ hreserve cR hcR htrim v‖) ≤
      ENNReal.ofReal (cR * jetKernelDatumConstant r c₁ cΓ * ∏ i, ‖v i‖) := by
  let T := fun d => S.vertexContinuous Q hκ D k hd hr d ε ζ hε hζ hreserve cR hcR htrim
  let M := fun d : JetKernelOneStepColorDatum (r + 1) => S.vertexNormalized Q d ζ
  have hnorm (d : JetKernelOneStepColorDatum (r + 1)) :
      ENNReal.ofReal ‖T d v‖ ≤ ENNReal.ofReal cR * (M d v).pretrimNorm Q.κ Q.ρ Q.s := by
    rw [← (jetKernelTreeNormedChart p (jetKernelHalfNormParameters Q)).norm_eq (T d v)]
    exact htrim (M d v)
  have hA := ((S.oneStepEstimate Q.ρ ε ζ Q.rho_pos hε) hζ hreserve).1
    (r + 1) (by omega) (fun i => (v i).val)
  have hA' : (∑' d : JetKernelOneStepColorDatum (r + 1), (M d v).pretrimNorm Q.κ Q.ρ Q.s) ≤
      ENNReal.ofReal (jetKernelDatumConstant r c₁ cΓ) * ∏ i, ENNReal.ofReal ‖v i‖ := by
    simp_rw [M, S.vertexNormalized_apply Q, jetKernelFiniteInputSpace_norm_eq] at *
    simpa only [jetKernelDatumConstant, Nat.add_sub_cancel] using hA
  calc
    _ ≤ ∑' d, ENNReal.ofReal cR * (M d v).pretrimNorm Q.κ Q.ρ Q.s :=
      ENNReal.tsum_le_tsum hnorm
    _ = ENNReal.ofReal cR * ∑' d, (M d v).pretrimNorm Q.κ Q.ρ Q.s :=
      ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal cR *
        (ENNReal.ofReal (jetKernelDatumConstant r c₁ cΓ) * ∏ i, ENNReal.ofReal ‖v i‖) :=
      mul_le_mul' le_rfl hA'
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hcR,
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
        ← ENNReal.ofReal_mul (by
          unfold jetKernelDatumConstant
          have := S.line_pos
          have := S.gram_pos
          positivity)]

/-- The normally convergent full datum sum, as a continuous multilinear map. -/
@[expose] noncomputable def JetKernelTreeShellControl.homogeneousContinuous :
    ContinuousMultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
      (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)) :=
  jetKernelDatumSumContinuous_of_normBound
    (fun d => S.vertexContinuous Q hκ D k hd hr d ε ζ hε hζ hreserve cR hcR htrim)
    (cR * jetKernelDatumConstant r c₁ cΓ) (by
      unfold jetKernelDatumConstant
      have := S.line_pos
      have := S.gram_pos
      positivity)
    (S.vertexContinuous_sum_norm_le Q hκ D k hd hr ε ζ hε hζ hreserve cR hcR htrim)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `JetKernelTreeShellControl.vertexContinuous_sum_norm_le`

```lean
theorem JetKernelTreeShellControl.vertexContinuous_sum_norm_le
 (v: Fin (r + 1) → JetKernelFiniteInputSpace p Q):
 (∑' d, ENNReal.ofReal
 ‖S.vertexContinuous Q hκ D k hd hr d ε ζ hε hζ hreserve cR hcR htrim v‖) ≤
 ENNReal.ofReal (cR * jetKernelDatumConstant r c₁ cΓ * ∏ i, ‖v i‖)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.homogeneousContinuous`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.homogeneousContinuous:
 ContinuousMultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
 (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
