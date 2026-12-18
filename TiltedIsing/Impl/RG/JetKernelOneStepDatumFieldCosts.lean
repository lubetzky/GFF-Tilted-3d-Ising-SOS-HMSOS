-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepDatumENNReal
import Mathlib.Tactic

/-! # Exact field costs of a primitive datum

 Every contracted occurrence belongs to one complete
input and one of the two covariance blocks.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {L X H : Type*} [AddCommGroup X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {s : ℕ} [Nonempty (Fin s)] {f e : Fin s → ℕ} {mass : Fin s → ℝ} {lam : ℝ}

/-- Summing actual contracted capacities counts the two covariance
blocks exactly once. -/
theorem JetKernelOneStepNormData.contracted_degree
    (D : JetKernelOneStepNormData L X H f e mass lam) :
    (∑ i, (f i - e i)) = D.q + D.q := by
  have hc := Fintype.card_congr
    (Equiv.sigmaFiberEquiv (Sum.elim D.datum.blackVertex D.datum.whiteVertex))
  simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin] at hc
  simpa only [← Nat.card_eq_fintype_card, D.capacity] using hc

/-- The retained and contracted products are precisely one retained
cost per output field and two contracted costs per covariance pair. -/
theorem JetKernelOneStepNormData.field_costs
    (D : JetKernelOneStepNormData L X H f e mass lam) (a τ : ℝ) :
    (∏ i, a ^ (e i) * τ ^ (f i - e i)) = a ^ D.n * τ ^ (D.q + D.q) := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, ← D.retained_degree, D.contracted_degree]

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `JetKernelOneStepNormData.contracted_degree`

```lean
theorem JetKernelOneStepNormData.contracted_degree
 (D: JetKernelOneStepNormData L X H f e mass lam):
 (∑ i, (f i - e i)) = D.q + D.q
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernelOneStepNormData.field_costs`

```lean
theorem JetKernelOneStepNormData.field_costs
 (D: JetKernelOneStepNormData L X H f e mass lam) (a τ : ℝ):
 (∏ i, a ^ (e i) * τ ^ (f i - e i)) = a ^ D.n * τ ^ (D.q + D.q)
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
