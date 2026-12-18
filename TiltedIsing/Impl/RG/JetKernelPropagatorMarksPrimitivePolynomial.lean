-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksInterpolation
public import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import Mathlib.Tactic

/-!
# Polynomiality of the actual infinite-position selected contraction
 The datum fixes the number q of contracted
pairs. Its internal sum remains a polynomial of degree at most q.
The finite interpolation argument avoids any differentiation under an
infinite spatial sum.
-/

public section
open Classical Polynomial
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Polynomial dependence of the actual signed selected contraction.
The node summability premise is the positive spatial estimate at the
finitely many interpolation nodes; no analytic-path premise occurs. -/
theorem jetPropagatorMark_contraction_polynomial_of_node_summable
    {L X : Type*} {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g δg : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (v : Fin (q + 1) → ℂ) (hv : Function.Injective v)
    (α : Fin n → L) (x : Fin n → X)
    (hs : ∀ j, Summable (fun z : Fin (q + q) → L × X =>
      jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a
          (jetKernelOneStepCovariance (fun l m => g l m + v j * δg l m) z))) :
    ∃ P : Polynomial ℂ, P.degree < (q + 1 : ℕ) ∧
      ∀ θ, P.eval θ = jetKernelOneStepContraction a
        (fun l m => g l m + θ * δg l m) K α x := by
  let P := fun z : Fin (q + q) → L × X =>
    Polynomial.C (jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x)) *
      jetPropagatorMarkVertexPolynomial a (jetKernelOneStepCovariance g z)
        (jetKernelOneStepCovariance δg z)
  have heval (z : Fin (q + q) → L × X) (θ : ℂ) :
      (P z).eval θ =
        jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
          renormalizedVertexCumulant a
            (jetKernelOneStepCovariance (fun l m => g l m + θ * δg l m) z) := by
    rw [show P z = _ from rfl, Polynomial.eval_mul, Polynomial.eval_C,
      jetPropagatorMark_vertex_polynomial a heven]
    rfl
  have hdegree (z : Fin (q + q) → L × X) : (P z).degree < Fintype.card (Fin (q + 1)) := by
    have hn : (P z).natDegree ≤ q :=
      (Polynomial.natDegree_C_mul_le _ _).trans (jetPropagatorMark_vertex_natDegree_le _ _ _)
    rw [Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hn))
  obtain ⟨Q, hQ, hsum⟩ := jetPropagatorMark_polynomial_tsum_of_node_summable v hv P hdegree
    (fun j => by simpa only [heval] using hs j)
  refine ⟨Q, by simpa only [Fintype.card_fin] using hQ, ?_⟩
  intro θ
  rw [← (hsum θ).2]
  simp only [heval, jetKernelOneStepContraction]

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_contraction_polynomial_of_node_summable`

```lean
theorem jetPropagatorMark_contraction_polynomial_of_node_summable
 {L X: Type*} {s q n: ℕ} [Nonempty (Fin s)]
 (a: GaussianOccurrenceFamily (Fin s) (q + q + n))
 (heven: ∀ i, Even (a.words i).length)
 (g δg: (L × X) → (L × X) → ℂ)
 (K: (i: Fin s) → (Fin (a.words i).length → L) →
 (Fin (a.words i).length → X) → ℂ)
 (v: Fin (q + 1) → ℂ) (hv: Function.Injective v)
 (α : Fin n → L) (x: Fin n → X)
 (hs: ∀ j, Summable (fun z: Fin (q + q) → L × X =>
 jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
 renormalizedVertexCumulant a
 (jetKernelOneStepCovariance (fun l m => g l m + v j * δg l m) z))):
 ∃ P: Polynomial ℂ, P.degree < (q + 1 : ℕ) ∧
 ∀ θ, P.eval θ = jetKernelOneStepContraction a
 (fun l m => g l m + θ * δg l m) K α x
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
