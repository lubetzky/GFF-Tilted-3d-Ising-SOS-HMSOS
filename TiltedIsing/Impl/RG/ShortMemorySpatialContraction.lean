-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemoryVertexAmplitudes
import Mathlib.Tactic

/-!
# Finite-volume spatial contractions at a GN vertex

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]: sum the spanning propagators in the spatial ℓ¹ norm,
and estimate the uncontracted fields by Gram–Hadamard. The definition
below is the spatial contraction formula, including the exponential-series
branching factorial. It is not a carrier with a postulated amplitude bound.
The space `X` can be any finite torus; no estimate involves its cardinality.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- A single ordered GN contraction, with `n` spanning edges and `m`
remaining contractions. Positions of the children are summed, and the root
position is fixed (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). All Gram vectors may depend on every
position, as they do in the forest-interpolated determinant. -/
@[expose] noncomputable def shortMemorySpatialContraction
    {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n m : ℕ} (edge : Fin n → X → X → ℂ)
    (left right : X → (Fin n → X) → Fin m → H)
    (child : Fin n → X → ℂ) (root : X) : ℂ :=
  (Nat.factorial n : ℂ)⁻¹ * ∑ y : Fin n → X,
    (∏ i, edge i root (y i) * child i (y i)) *
      (Matrix.of fun i j => inner ℂ (left root y i) (right root y j)).det

/-- Anchored spatial convolution, with the determinant estimated before
the spatial sums. The row bounds are the shell ℓ¹ bounds; `a` consists of
the norms of the input child kernels. In particular this holds when sites
or field occurrences coincide. -/
theorem shortMemorySpatialContraction_bound
    {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n m : ℕ} (edge : Fin n → X → X → ℂ)
    (left right : X → (Fin n → X) → Fin m → H)
    (child : Fin n → X → ℂ) (root : X) (B a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hedge : ∀ i, ∑ y, ‖edge i root y‖ ≤ B i)
    (hchild : ∀ i y, ‖child i y‖ ≤ a i)
    (hl : ∀ y i, ‖left root y i‖ ≤ 1)
    (hr : ∀ y i, ‖right root y i‖ ≤ 1) :
    ‖shortMemorySpatialContraction edge left right child root‖ ≤
      (Nat.factorial n : ℝ)⁻¹ * ∏ i, B i * a i := by
  have hB (i : Fin n) : 0 ≤ B i :=
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans (hedge i)
  unfold shortMemorySpatialContraction
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ y : Fin n → X,
        ‖(∏ i, edge i root (y i) * child i (y i)) *
          (Matrix.of fun i j => inner ℂ (left root y i) (right root y j)).det‖ :=
      norm_sum_le _ _
    _ ≤ ∑ y : Fin n → X, ∏ i, ‖edge i root (y i)‖ * a i := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_mul]
      calc
        _ ≤ ‖∏ i, edge i root (y i) * child i (y i)‖ * 1 :=
          mul_le_mul_of_nonneg_left
            (shortMemory_normalized_gram_det_le_one _ _ (hl y) (hr y)) (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_one, norm_prod]
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro i _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hchild i (y i)) (norm_nonneg _)
    _ = ∏ i, ∑ y : X, ‖edge i root y‖ * a i :=
      (Fintype.prod_sum (fun (i : Fin n) (y : X) => ‖edge i root y‖ * a i)).symm
    _ ≤ ∏ i, B i * a i := by
      apply Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg
        (fun y _ => mul_nonneg (norm_nonneg _) (ha i)))
      intro i _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hedge i) (ha i)

/-- No volume factor is lost for a block of normalized shell edges and
unit child kernels. The branching factorial is retained explicitly. -/
theorem shortMemorySpatialContraction_normalized_bound
    {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n m : ℕ} (edge : Fin n → X → X → ℂ)
    (left right : X → (Fin n → X) → Fin m → H)
    (child : Fin n → X → ℂ) (root : X)
    (hedge : ∀ i, ∑ y, ‖edge i root y‖ ≤ 1)
    (hchild : ∀ i y, ‖child i y‖ ≤ 1)
    (hl : ∀ y i, ‖left root y i‖ ≤ 1)
    (hr : ∀ y i, ‖right root y i‖ ≤ 1) :
    ‖shortMemorySpatialContraction edge left right child root‖ ≤
      (Nat.factorial n : ℝ)⁻¹ := by
  simpa using shortMemorySpatialContraction_bound edge left right child root
    (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) hedge hchild hl hr

end TiltedIsing.Impl.RG
