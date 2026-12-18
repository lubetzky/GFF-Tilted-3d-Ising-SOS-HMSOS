-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksPolynomial
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# Polynomiality survives the internal position sum
 A fixed datum has a fixed number of covariance
pairs. Its spatial sum is still a polynomial, even with infinite-range
inputs: interpolate at finitely many nodes before exchanging any sums.
Absolute convergence is needed only at those nodes.
-/

public section
open Classical Polynomial
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The whole determinant polynomial has degree at most the number of
contracted pairs. Repeated covariance entries require no exception. -/
theorem jetPropagatorMark_det_natDegree_le {q : ℕ}
    (C δC : Matrix (Fin q) (Fin q) ℂ) :
    (jetPropagatorMarkMatrixPolynomial C δC).det.natDegree ≤ q := by
  have he : jetPropagatorMarkMatrixPolynomial C δC =
      (Polynomial.X : ℂ[X]) • δC.map Polynomial.C + C.map Polynomial.C := by
    ext i j
    simp [jetPropagatorMarkMatrixPolynomial, add_comm]
  rw [he]
  simpa using Polynomial.natDegree_det_X_add_C_le δC C

/-- Replica signs and finite partition summation preserve that degree. -/
theorem jetPropagatorMark_replica_natDegree_le
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (b w : Fin q → V) (C δC : Matrix (Fin q) (Fin q) ℂ) :
    (jetPropagatorMarkReplicaPolynomial b w C δC).natDegree ≤ q := by
  unfold jetPropagatorMarkReplicaPolynomial
  apply (Polynomial.natDegree_sum_le _ _).trans
  apply Multiset.max_le_of_forall_le
  intro x hx
  simp only [Multiset.mem_map, Finset.mem_univ_val, true_and, exists_imp] at hx
  obtain ⟨P, rfl⟩ := hx
  exact (Polynomial.natDegree_C_mul_le _ _).trans (jetPropagatorMark_det_natDegree_le _ _)

/-- A signed selected vertex has the same finite degree bound. -/
theorem jetPropagatorMark_vertex_natDegree_le
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (C δC : Matrix (Fin q) (Fin q) ℂ) :
    (jetPropagatorMarkVertexPolynomial a C δC).natDegree ≤ q :=
  (Polynomial.natDegree_C_mul_le _ _).trans (jetPropagatorMark_replica_natDegree_le _ _ _ _)

/-- Summing a uniformly bounded-degree family needs convergence at only
finitely many interpolation nodes. The result is a genuine polynomial
on the whole complex plane, not merely a pointwise limit on a disc. -/
theorem jetPropagatorMark_polynomial_tsum_of_node_summable
    {I J : Type*} [Fintype J] (v : J → ℂ) (hv : Function.Injective v)
    (P : I → Polynomial ℂ) (hdeg : ∀ i, (P i).degree < Fintype.card J)
    (hs : ∀ j, Summable (fun i => (P i).eval (v j))) :
    ∃ Q : Polynomial ℂ, Q.degree < Fintype.card J ∧
      ∀ θ, Summable (fun i => (P i).eval θ) ∧
        (∑' i, (P i).eval θ) = Q.eval θ := by
  let Q := Lagrange.interpolate Finset.univ v (fun j => ∑' i, (P i).eval (v j))
  have hvs : Set.InjOn v (Finset.univ : Finset J) := hv.injOn
  have hQ : Q.degree < Fintype.card J := by
    simpa only [Q, Finset.card_univ] using
      (Lagrange.degree_interpolate_lt (fun j => ∑' i, (P i).eval (v j)) hvs)
  refine ⟨Q, hQ, ?_⟩
  have he (i : I) (θ : ℂ) : (P i).eval θ =
      ∑ j : J, (P i).eval (v j) * (Lagrange.basis Finset.univ v j).eval θ := by
    have hh := Lagrange.eq_interpolate hvs (by simpa using hdeg i)
    have hh' := congrArg (Polynomial.eval θ) hh
    simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C] using hh'
  intro θ
  have hn (j : J) : Summable (fun i => (P i).eval (v j) *
      (Lagrange.basis Finset.univ v j).eval θ) := (hs j).mul_right _
  have hfun : (fun i => (P i).eval θ) = fun i =>
      ∑ j : J, (P i).eval (v j) * (Lagrange.basis Finset.univ v j).eval θ :=
    funext (fun i => he i θ)
  constructor
  · rw [hfun]
    exact summable_sum (fun j _ => hn j)
  · rw [hfun]
    rw [Summable.tsum_finsetSum (fun j _ => hn j)]
    simp only [Q, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, tsum_mul_right]

/-- A finite interpolation representation in a normed carrier is
entire. This is the vector-valued polynomial bridge used for the actual
finite-norm trimmed datum after its scalar coefficients are identified. -/
theorem jetPropagatorMark_interpolated_differentiable
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype J]
    (v : J → ℂ) (F : ℂ → E)
    (hF : ∀ θ, F θ = ∑ j : J, (Lagrange.basis Finset.univ v j).eval θ • F (v j)) :
    Differentiable ℂ F := by
  have he : F = fun θ => ∑ j : J, (Lagrange.basis Finset.univ v j).eval θ • F (v j) :=
    funext hF
  rw [he]
  exact Differentiable.fun_sum (fun j _ =>
    (Lagrange.basis Finset.univ v j).differentiable.smul_const (F (v j)))

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_det_natDegree_le`

```lean
theorem jetPropagatorMark_det_natDegree_le {q: ℕ}
 (C δC: Matrix (Fin q) (Fin q) ℂ):
 (jetPropagatorMarkMatrixPolynomial C δC).det.natDegree ≤ q
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_replica_natDegree_le`

```lean
theorem jetPropagatorMark_replica_natDegree_le
 {V: Type*} [Fintype V] [LinearOrder V] {q: ℕ}
 (b w: Fin q → V) (C δC: Matrix (Fin q) (Fin q) ℂ):
 (jetPropagatorMarkReplicaPolynomial b w C δC).natDegree ≤ q
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_vertex_natDegree_le`

```lean
theorem jetPropagatorMark_vertex_natDegree_le
 {r q n: ℕ} (a: GaussianOccurrenceFamily (Fin r) (q + q + n))
 (C δC: Matrix (Fin q) (Fin q) ℂ):
 (jetPropagatorMarkVertexPolynomial a C δC).natDegree ≤ q :=
 (Polynomial.natDegree_C_mul_le _ _).trans (jetPropagatorMark_replica_natDegree_le _ _ _ _)

/-- Summing a uniformly bounded-degree family needs convergence at only
finitely many interpolation nodes. The result is a genuine polynomial
on the whole complex plane, not merely a pointwise limit on a disc. -/
theorem jetPropagatorMark_polynomial_tsum_of_node_summable
 {I J: Type*} [Fintype J] (v: J → ℂ) (hv: Function.Injective v)
 (P: I → Polynomial ℂ) (hdeg: ∀ i, (P i).degree < Fintype.card J)
 (hs: ∀ j, Summable (fun i => (P i).eval (v j))):
 ∃ Q: Polynomial ℂ, Q.degree < Fintype.card J ∧
 ∀ θ, Summable (fun i => (P i).eval θ) ∧
 (∑' i, (P i).eval θ) = Q.eval θ
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_interpolated_differentiable`

```lean
theorem jetPropagatorMark_interpolated_differentiable
 {E J: Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype J]
 (v: J → ℂ) (F: ℂ → E)
 (hF: ∀ θ, F θ = ∑ j: J, (Lagrange.basis Finset.univ v j).eval θ • F (v j)):
 Differentiable ℂ F
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
