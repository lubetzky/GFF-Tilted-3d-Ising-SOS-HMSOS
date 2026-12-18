-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteDatum
import Mathlib.Tactic

/-! # Normally summing the actual multilinear datum maps

 Normal convergence is
pointwise on the full input tuple, with a uniform product bound.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {r : ℕ}

/-- A finite ENNReal total norm gives the usual absolute summability. -/
theorem jetKernelDatum_summable_of_sum_norm_le
    (T : I → ContinuousMultilinearMap ℂ (fun _ : Fin r => E) F)
    (A : ℝ) (hT : ∀ v, (∑' i, ENNReal.ofReal ‖T i v‖) ≤
      ENNReal.ofReal (A * ∏ k, ‖v k‖)) (v : Fin r → E) :
    Summable (fun i => ‖T i v‖) := by
  have hs := ENNReal.summable_toReal ((hT v).trans_lt ENNReal.ofReal_lt_top).ne
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hs

/-- Normally convergent datum sums are multilinear on the whole carrier. -/
@[expose] noncomputable def jetKernelDatumSumMultilinear_of_normBound
    (T : I → ContinuousMultilinearMap ℂ (fun _ : Fin r => E) F)
    (A : ℝ) (hT : ∀ v, (∑' i, ENNReal.ofReal ‖T i v‖) ≤
      ENNReal.ofReal (A * ∏ k, ‖v k‖)) :
    MultilinearMap ℂ (fun _ : Fin r => E) F where
  toFun v := ∑' i, T i v
  map_update_add' v k x y := by
    simp_rw [ContinuousMultilinearMap.map_update_add]
    exact (jetKernelDatum_summable_of_sum_norm_le T A hT _).of_norm.tsum_add
      (jetKernelDatum_summable_of_sum_norm_le T A hT _).of_norm
  map_update_smul' v k c x := by
    simp_rw [ContinuousMultilinearMap.map_update_smul]
    exact tsum_const_smul'' c

/-- The normal sum has the same homogeneous product bound. -/
theorem jetKernelDatumSum_norm_le_of_normBound
    (T : I → ContinuousMultilinearMap ℂ (fun _ : Fin r => E) F)
    (A : ℝ) (hA : 0 ≤ A) (hT : ∀ v, (∑' i, ENNReal.ofReal ‖T i v‖) ≤
      ENNReal.ofReal (A * ∏ k, ‖v k‖)) (v : Fin r → E) :
    ‖jetKernelDatumSumMultilinear_of_normBound T A hT v‖ ≤ A * ∏ k, ‖v k‖ := by
  have hs := jetKernelDatum_summable_of_sum_norm_le T A hT v
  have hb := hT v
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (T i v)) hs] at hb
  have hb' : (∑' i, ‖T i v‖) ≤ A * ∏ k, ‖v k‖ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))).mp hb
  exact (norm_tsum_le_tsum_norm hs).trans hb'

/-- Continuity of the normal sum follows from the summed datum bound. -/
@[expose] noncomputable def jetKernelDatumSumContinuous_of_normBound
    (T : I → ContinuousMultilinearMap ℂ (fun _ : Fin r => E) F)
    (A : ℝ) (hA : 0 ≤ A) (hT : ∀ v, (∑' i, ENNReal.ofReal ‖T i v‖) ≤
      ENNReal.ofReal (A * ∏ k, ‖v k‖)) :
    ContinuousMultilinearMap ℂ (fun _ : Fin r => E) F :=
  (jetKernelDatumSumMultilinear_of_normBound T A hT).mkContinuous A
    (jetKernelDatumSum_norm_le_of_normBound T A hA hT)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `jetKernelDatum_summable_of_sum_norm_le`

```lean
theorem jetKernelDatum_summable_of_sum_norm_le
 (T: I → ContinuousMultilinearMap ℂ (fun _ : Fin r => E) F)
 (A: ℝ) (hT: ∀ v, (∑' i, ENNReal.ofReal ‖T i v‖) ≤
 ENNReal.ofReal (A * ∏ k, ‖v k‖)) (v: Fin r → E):
 Summable (fun i => ‖T i v‖)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelDatumSumMultilinear_of_normBound`

```lean
@[expose] noncomputable def jetKernelDatumSumMultilinear_of_normBound
 (T: I → ContinuousMultilinearMap ℂ (fun _ : Fin r => E) F)
 (A: ℝ) (hT: ∀ v, (∑' i, ENNReal.ofReal ‖T i v‖) ≤
 ENNReal.ofReal (A * ∏ k, ‖v k‖)):
 MultilinearMap ℂ (fun _ : Fin r => E) F
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelDatumSum_norm_le_of_normBound`

```lean
theorem jetKernelDatumSum_norm_le_of_normBound
 (T: I → ContinuousMultilinearMap ℂ (fun _ : Fin r => E) F)
 (A: ℝ) (hA: 0 ≤ A) (hT: ∀ v, (∑' i, ENNReal.ofReal ‖T i v‖) ≤
 ENNReal.ofReal (A * ∏ k, ‖v k‖)) (v: Fin r → E):
 ‖jetKernelDatumSumMultilinear_of_normBound T A hT v‖ ≤ A * ∏ k, ‖v k‖
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelDatumSumContinuous_of_normBound`

```lean
@[expose] noncomputable def jetKernelDatumSumContinuous_of_normBound
 (T: I → ContinuousMultilinearMap ℂ (fun _ : Fin r => E) F)
 (A: ℝ) (hA: 0 ≤ A) (hT: ∀ v, (∑' i, ENNReal.ofReal ‖T i v‖) ≤
 ENNReal.ofReal (A * ∏ k, ‖v k‖)):
 ContinuousMultilinearMap ℂ (fun _ : Fin r => E) F
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
