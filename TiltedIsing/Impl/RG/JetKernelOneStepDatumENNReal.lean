-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepNormData
import Mathlib.Tactic

/-! # Extended nonnegative mass of a primitive datum

 The real signed mass is summable as a consequence of
primitive data, so its ENNReal sum equals its real norm without a
finiteness premise for any contracted kernel.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

variable {L X H : Type*} [AddCommGroup X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {s : ℕ} [Nonempty (Fin s)] {f e : Fin s → ℕ} {mass : Fin s → ℝ} {lam : ℝ}

/-- Absolute summability of the actual weighted, signed datum follows
from its primitive spatial data and whole-determinant Gram estimate. -/
theorem JetKernelOneStepNormData.norm_summable
    (D : JetKernelOneStepNormData L X H f e mass lam)
    (a τ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) :
    Summable (fun u : (Fin D.n → L) × {x : Fin D.n → X // x D.pin = 0} =>
      (4 / (s.factorial : ℝ) * ∏ i, a ^ (e i) * τ ^ (f i - e i)) *
        D.weight u.1 u.2.val *
          (‖jetKernelOneStepNormalizedContraction D.datum D.covariance D.kernel
            u.1 u.2.val‖ / (D.n.factorial : ℝ))) := by
  have hsp := jetKernelOneStep_complete_spatial_bound D.datum D.covariance D.kernel
    D.translate 1 (by norm_num) D.weight D.weight_nonneg D.pin D.root D.pivot D.pin_eq
    D.childWeight (fun i => (f i).factorial * mass i) D.childWeight_nonneg
    D.input_summable D.input_bound D.row lam hlam D.row_nonneg D.row_summable D.row_bound D.gluing
  exact (jetKernelOneStep_datum_norm_le_complete D.datum D.even D.covariance
    D.left D.right 1 (by norm_num) D.gram D.left_bound D.right_bound D.kernel
    D.weight D.weight_nonneg D.pin
    (4 / (s.factorial : ℝ) * ∏ i, a ^ (e i) * τ ^ (f i - e i)) (by positivity) hsp.1).1

/-- Exact ENNReal transport of the primitive norm, including every
factorial, spatial weight and field cost in the signed mass. -/
theorem JetKernelOneStepNormData.ofReal_norm
    (D : JetKernelOneStepNormData L X H f e mass lam)
    (a τ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) :
    ENNReal.ofReal (D.norm a τ) =
      ∑' u : (Fin D.n → L) × {x : Fin D.n → X // x D.pin = 0},
        ENNReal.ofReal ((4 / (s.factorial : ℝ) * ∏ i, a ^ (e i) * τ ^ (f i - e i)) *
          D.weight u.1 u.2.val *
            (‖jetKernelOneStepNormalizedContraction D.datum D.covariance D.kernel
              u.1 u.2.val‖ / (D.n.factorial : ℝ))) := by
  unfold JetKernelOneStepNormData.norm jetKernelOneStepDatumNorm
  exact ENNReal.ofReal_tsum_of_nonneg
    (fun u => mul_nonneg (mul_nonneg (by positivity) (D.weight_nonneg _ _))
      (div_nonneg (_root_.norm_nonneg _) (Nat.cast_nonneg _)))
    (D.norm_summable a τ ha hτ hlam)

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `JetKernelOneStepNormData.norm_summable`

```lean
theorem JetKernelOneStepNormData.norm_summable
 (D: JetKernelOneStepNormData L X H f e mass lam)
 (a τ : ℝ) (ha: 0 ≤ a) (hτ : 0 ≤ τ) (hlam: 0 ≤ lam):
 Summable (fun u: (Fin D.n → L) × {x: Fin D.n → X // x D.pin = 0} =>
 (4 / (s.factorial: ℝ) * ∏ i, a ^ (e i) * τ ^ (f i - e i)) *
 D.weight u.1 u.2.val *
 (‖jetKernelOneStepNormalizedContraction D.datum D.covariance D.kernel
 u.1 u.2.val‖ / (D.n.factorial: ℝ)))
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernelOneStepNormData.ofReal_norm`

```lean
theorem JetKernelOneStepNormData.ofReal_norm
 (D: JetKernelOneStepNormData L X H f e mass lam)
 (a τ : ℝ) (ha: 0 ≤ a) (hτ : 0 ≤ τ) (hlam: 0 ≤ lam):
 ENNReal.ofReal (D.norm a τ) =
 ∑' u: (Fin D.n → L) × {x: Fin D.n → X // x D.pin = 0},
 ENNReal.ofReal ((4 / (s.factorial: ℝ) * ∏ i, a ^ (e i) * τ ^ (f i - e i)) *
 D.weight u.1 u.2.val *
 (‖jetKernelOneStepNormalizedContraction D.datum D.covariance D.kernel
 u.1 u.2.val‖ / (D.n.factorial: ℝ)))
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
