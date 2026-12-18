-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepAlternating
import Mathlib.Tactic

/-!
# Signed retained-field reindexing after antisymmetrization

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. These identities retain
the fermionic permutation sign before taking absolute values. They apply
to every raw coefficient, with no convergence or distinct-label premise.
They concern the alternating coefficient; identifying a relabeled
occurrence datum with this coefficient is a separate vertex identity.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The sign already in the selected cumulant cancels the external
permutation sign of an alternating kernel. Repeated physical labels and
positions are included. -/
theorem jetKernelTree_retained_sign_cancel {L X : Type*} {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign σ : ℂ) *
      jetKernelOneStepAlternating K (α ∘ σ) (x ∘ σ) =
        jetKernelOneStepAlternating K α x := by
  rw [jetKernelOneStepAlternating_comp]
  rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h]

/-- A retained-field permutation of the raw coefficient passes through
the alternating projection with its exact sign. This reindexes the finite
permutation sum and does not change a spatial or internal-label sum. -/
theorem jetKernelTree_alternating_retained_reindex {L X : Type*} {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    jetKernelOneStepAlternating
      (fun β y => (Equiv.Perm.sign σ : ℂ) * K (β ∘ σ) (y ∘ σ)) α x =
        jetKernelOneStepAlternating K α x := by
  classical
  unfold jetKernelOneStepAlternating
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight σ)]
  simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Int.cast_mul,
    Units.val_mul, Equiv.Perm.coe_mul, Function.comp_def]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  ring

/-- Summing every signed retained permutation repeats the same term
exactly n! times. Selecting one canonical representative removes that
multiplicity; an unweighted permutation sum cannot do so. -/
theorem jetKernelTree_retained_orbit_sum {L X : Type*} {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
      jetKernelOneStepAlternating K (α ∘ σ) (x ∘ σ)) =
        (n.factorial : ℂ) * jetKernelOneStepAlternating K α x := by
  simp only [jetKernelTree_retained_sign_cancel, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end TiltedIsing.Impl.RG

/-!
## Verbatim helper and diagnostic statements

### `jetKernelTree_retained_sign_cancel`

```lean
theorem jetKernelTree_retained_sign_cancel {L X : Type*} {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign σ : ℂ) *
      jetKernelOneStepAlternating K (α ∘ σ) (x ∘ σ) =
        jetKernelOneStepAlternating K α x
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder colon, including any displayed let.
Scope and source mapping: the declaration docstring above; this is an internal helper or diagnostic, not a source-node completion.

### `jetKernelTree_alternating_retained_reindex`

```lean
theorem jetKernelTree_alternating_retained_reindex {L X : Type*} {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    jetKernelOneStepAlternating
      (fun β y => (Equiv.Perm.sign σ : ℂ) * K (β ∘ σ) (y ∘ σ)) α x =
        jetKernelOneStepAlternating K α x
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder colon, including any displayed let.
Scope and source mapping: the declaration docstring above; this is an internal helper or diagnostic, not a source-node completion.

### `jetKernelTree_retained_orbit_sum`

```lean
theorem jetKernelTree_retained_orbit_sum {L X : Type*} {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
      jetKernelOneStepAlternating K (α ∘ σ) (x ∘ σ)) =
        (n.factorial : ℂ) * jetKernelOneStepAlternating K α x
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder colon, including any displayed let.
Scope and source mapping: the declaration docstring above; this is an internal helper or diagnostic, not a source-node completion.
-/
