-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeContraction
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# Polynomial dependence of a signed vertex on the propagator

The proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. The finite identity here
uses the actual signed Berezin cumulant, including its external
coefficient. No minors or absolute values replace the determinant.
-/

public section
open Classical Polynomial
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The covariance pencil as a matrix over the polynomial ring. -/
@[expose] noncomputable def jetPropagatorMarkMatrixPolynomial {q : ℕ}
    (C δC : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ[X] :=
  fun i j => Polynomial.C (C i j) + Polynomial.X * Polynomial.C (δC i j)

/-- `C,δC` are arbitrary matrices, including singular
ones and repeated physical entries. Evaluation gives the whole
determinant of the perturbed covariance, for every complex `θ`. -/
theorem jetPropagatorMark_det_polynomial {q : ℕ}
    (C δC : Matrix (Fin q) (Fin q) ℂ) (θ : ℂ) :
    (jetPropagatorMarkMatrixPolynomial C δC).det.eval θ =
      (Matrix.of fun i j => C i j + θ * δC i j).det := by
  change (Polynomial.evalRingHom θ) _ = _
  rw [(Polynomial.evalRingHom θ).map_det]
  congr 1
  ext i j
  change (Polynomial.C (C i j) + Polynomial.X * Polynomial.C (δC i j)).eval θ = _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Matrix.of_apply]

/-- The finite replica projection as a polynomial in the perturbation. -/
@[expose] noncomputable def jetPropagatorMarkReplicaPolynomial
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (b w : Fin q → V) (C δC : Matrix (Fin q) (Fin q) ℂ) : ℂ[X] :=
  ∑ P : Setoid V, Polynomial.C ((wickPartitionCoefficient P : ℝ) : ℂ) *
    (jetPropagatorMarkMatrixPolynomial
      (gaussianReplicaMatrix P b w C) (gaussianReplicaMatrix P b w δC)).det

/-- The actual replica connected moment is a finite
polynomial on the entire complex plane; the partition signs remain. -/
theorem jetPropagatorMark_replica_polynomial
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (b w : Fin q → V) (C δC : Matrix (Fin q) (Fin q) ℂ) (θ : ℂ) :
    (jetPropagatorMarkReplicaPolynomial b w C δC).eval θ =
      gaussianReplicaConnectedMoment b w (fun i j => C i j + θ * δC i j) := by
  simp only [jetPropagatorMarkReplicaPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, jetPropagatorMark_det_polynomial,
    gaussianReplicaConnectedMoment, Algebra.smul_def]
  apply Finset.sum_congr rfl
  intro P _
  have hm : (Matrix.of fun i j => gaussianReplicaMatrix P b w C i j +
      θ * gaussianReplicaMatrix P b w δC i j) =
      gaussianReplicaMatrix P b w (fun i j => C i j + θ * δC i j) := by
    ext i j
    simp only [gaussianReplicaMatrix, Matrix.of_apply]
    split_ifs <;> simp
  rw [hm]
  rfl

/-- Polynomial of the actual signed vertex cumulant, with its external
Grassmann coordinate and occurrence sign. -/
@[expose] noncomputable def jetPropagatorMarkVertexPolynomial
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (C δC : Matrix (Fin q) (Fin q) ℂ) : ℂ[X] :=
  Polynomial.C (a.wickSign *
    (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))) *
    jetPropagatorMarkReplicaPolynomial a.blackVertex a.whiteVertex C δC

set_option backward.isDefEq.respectTransparency false in
/-- `a` is an even complete-word datum. The conclusion
identifies the polynomial with the actual signed Berezin cumulant at
every `θ`; no invertibility or distinctness premise occurs. This is
the finite vertex ingredient of tree polynomiality. -/
theorem jetPropagatorMark_vertex_polynomial
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C δC : Matrix (Fin q) (Fin q) ℂ) (θ : ℂ) :
    (jetPropagatorMarkVertexPolynomial a C δC).eval θ =
      renormalizedVertexCumulant a (fun i j => C i j + θ * δC i j) := by
  rw [jetPropagatorMarkVertexPolynomial, Polynomial.eval_mul,
    Polynomial.eval_C, jetPropagatorMark_replica_polynomial]
  unfold renormalizedVertexCumulant
  rw [a.physical_cumulant id id (renormalizedExternalVectors n) _ heven]
  simp only [Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  change (a.wickSign * _) * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex
    (fun i j => C i j + θ * δC i j) =
    (a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex
      (fun i j => C i j + θ * δC i j)) * _
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_det_polynomial`

```lean
theorem jetPropagatorMark_det_polynomial {q: ℕ}
 (C δC: Matrix (Fin q) (Fin q) ℂ) (θ : ℂ):
 (jetPropagatorMarkMatrixPolynomial C δC).det.eval θ =
 (Matrix.of fun i j => C i j + θ * δC i j).det
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.

### `jetPropagatorMark_replica_polynomial`

```lean
theorem jetPropagatorMark_replica_polynomial
 {V: Type*} [Fintype V] [LinearOrder V] {q: ℕ}
 (b w: Fin q → V) (C δC: Matrix (Fin q) (Fin q) ℂ) (θ : ℂ):
 (jetPropagatorMarkReplicaPolynomial b w C δC).eval θ =
 gaussianReplicaConnectedMoment b w (fun i j => C i j + θ * δC i j)
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.

### `jetPropagatorMark_vertex_polynomial`

```lean
theorem jetPropagatorMark_vertex_polynomial
 {r q n: ℕ} [Nonempty (Fin r)]
 (a: GaussianOccurrenceFamily (Fin r) (q + q + n))
 (heven: ∀ i, Even (a.words i).length)
 (C δC: Matrix (Fin q) (Fin q) ℂ) (θ : ℂ):
 (jetPropagatorMarkVertexPolynomial a C δC).eval θ =
 renormalizedVertexCumulant a (fun i j => C i j + θ * δC i j)
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.
-/
