-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeInfiniteExpansion
public import TiltedIsing.Impl.RG.JetKernelOneStepNormData
import Mathlib.Tactic

/-!
# Joint positive spatial bounds over all child choices
 This supplies joint spatial
convergence before the signed contraction is evaluated. The primitive
norm records may depend on the entire child tuple; no shared convergence
envelope or summability of a signed contracted output is assumed.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The complete positive spatial integrand of a primitive datum. -/
abbrev JetKernelTreePrimitiveConfigurations {L X H : Type*} [AddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℕ} [Nonempty (Fin r)] {f e : Fin r → ℕ} {M : Fin r → ℝ} {lam : ℝ}
    (D : JetKernelOneStepNormData L X H f e M lam) :=
  {y : Fin (D.q + D.q + D.n) → L × X //
    (y (Fin.natAdd (D.q + D.q) D.pin)).2 = 0}

/-- Complete spatial convergence and its bound, directly from the
primitive row and input data, before forming the signed kernel. -/
theorem jetKernelTreePrimitive_complete_bound
    {L X H : Type*} [AddCommGroup X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℕ} [Nonempty (Fin r)] {f e : Fin r → ℕ} {M : Fin r → ℝ} {lam : ℝ}
    (D : JetKernelOneStepNormData L X H f e M lam) (hlam : 0 ≤ lam) :
    Summable (fun y : JetKernelTreePrimitiveConfigurations D =>
      jetKernelOneStepCompleteMajorant D.datum D.covariance D.kernel 1 D.weight y.val) ∧
    (∑' y : JetKernelTreePrimitiveConfigurations D,
      jetKernelOneStepCompleteMajorant D.datum D.covariance D.kernel 1 D.weight y.val) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
        ((∏ i, ((f i).factorial : ℝ) * M i) * lam ^ (r - 1)) := by
  have hh := jetKernelOneStep_complete_spatial_bound D.datum D.covariance D.kernel
    D.translate 1 (by norm_num) D.weight D.weight_nonneg D.pin D.root D.pivot D.pin_eq
    D.childWeight (fun i => (f i).factorial * M i) D.childWeight_nonneg
    D.input_summable D.input_bound D.row lam hlam D.row_nonneg D.row_summable D.row_bound D.gluing
  simpa only [D.capacity, one_pow, one_mul] using hh

/-- Independent real input masses give a summable joint majorant for
all child tuples and all spatial configurations. The bound used here
is the proved complete spatial estimate, not the norm of a contracted
kernel, so it justifies subsequent signed Fubini interchanges. -/
theorem jetKernelTreePrimitive_joint_complete_summable
    {L X H : Type*} [AddCommGroup X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℕ} [Nonempty (Fin r)] (f e : Fin r → ℕ) (I : Fin r → Type*)
    (M : (i : Fin r) → I i → ℝ) (hM : ∀ i t, 0 ≤ M i t)
    (hMs : ∀ i, Summable (M i)) (lam : ℝ) (hlam : 0 ≤ lam)
    (D : (t : (i : Fin r) → I i) →
      JetKernelOneStepNormData L X H f e (fun i => M i (t i)) lam) :
    Summable (fun ty : Σ t : (i : Fin r) → I i, JetKernelTreePrimitiveConfigurations (D t) =>
      jetKernelOneStepCompleteMajorant (D ty.1).datum (D ty.1).covariance
        (D ty.1).kernel 1 (D ty.1).weight ty.2.val) := by
  have hprod : Summable (fun t : (i : Fin r) → I i => ∏ i, M i (t i)) := by
    have hi (i : Fin r) : Summable (fun t => ‖(M i t : ℂ)‖) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM i _)] using hMs i
    have hp := (jetKernelTree_finPi_product_hasSum r I (fun i t => (M i t : ℂ)) hi).1
    simpa only [norm_prod, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hM _ _)] using hp
  let B : ℝ := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
    (∏ i, ((f i).factorial : ℝ)) * lam ^ (r - 1)
  have hnonneg (ty : Σ t : (i : Fin r) → I i, JetKernelTreePrimitiveConfigurations (D t)) :
      0 ≤ jetKernelOneStepCompleteMajorant (D ty.1).datum (D ty.1).covariance
        (D ty.1).kernel 1 (D ty.1).weight ty.2.val := by
    unfold jetKernelOneStepCompleteMajorant jetKernelOneStepWickMajorant
    exact mul_nonneg (mul_nonneg ((D ty.1).weight_nonneg _ _) (norm_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
  have houter : Summable (fun t => ∑' y : JetKernelTreePrimitiveConfigurations (D t),
      jetKernelOneStepCompleteMajorant (D t).datum (D t).covariance (D t).kernel 1
        (D t).weight y.val) := by
    apply (hprod.mul_left B).of_nonneg_of_le (fun t => tsum_nonneg (fun y => hnonneg ⟨t,y⟩))
    intro t
    apply (jetKernelTreePrimitive_complete_bound (D t) hlam).2.trans_eq
    dsimp [B]
    rw [Finset.prod_mul_distrib]
    ring
  exact (summable_sigma_of_nonneg hnonneg).mpr
    ⟨fun t => (jetKernelTreePrimitive_complete_bound (D t) hlam).1, houter⟩

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreePrimitive_complete_bound`

```lean
theorem jetKernelTreePrimitive_complete_bound
    {L X H : Type*} [AddCommGroup X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℕ} [Nonempty (Fin r)] {f e : Fin r → ℕ} {M : Fin r → ℝ} {lam : ℝ}
    (D : JetKernelOneStepNormData L X H f e M lam) (hlam : 0 ≤ lam) :
    Summable (fun y : JetKernelTreePrimitiveConfigurations D =>
      jetKernelOneStepCompleteMajorant D.datum D.covariance D.kernel 1 D.weight y.val) ∧
    (∑' y : JetKernelTreePrimitiveConfigurations D,
      jetKernelOneStepCompleteMajorant D.datum D.covariance D.kernel 1 D.weight y.val) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
        ((∏ i, ((f i).factorial : ℝ) * M i) * lam ^ (r - 1))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreePrimitive_joint_complete_summable`

```lean
theorem jetKernelTreePrimitive_joint_complete_summable
    {L X H : Type*} [AddCommGroup X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℕ} [Nonempty (Fin r)] (f e : Fin r → ℕ) (I : Fin r → Type*)
    (M : (i : Fin r) → I i → ℝ) (hM : ∀ i t, 0 ≤ M i t)
    (hMs : ∀ i, Summable (M i)) (lam : ℝ) (hlam : 0 ≤ lam)
    (D : (t : (i : Fin r) → I i) →
      JetKernelOneStepNormData L X H f e (fun i => M i (t i)) lam) :
    Summable (fun ty : Σ t : (i : Fin r) → I i, JetKernelTreePrimitiveConfigurations (D t) =>
      jetKernelOneStepCompleteMajorant (D ty.1).datum (D ty.1).covariance
        (D ty.1).kernel 1 (D ty.1).weight ty.2.val)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
