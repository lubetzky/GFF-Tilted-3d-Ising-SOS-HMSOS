-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.Wick
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-!
# Finite-window Gaussian expectations with arbitrary covariance

The covariance restricted to a window in the proof of Lemma 4.2 [`lem:pattern-algebra`] need not be invertible.
We realize it as a marginal of a nonsingular doubled kernel, so the expectation
is an actual normalized Berezin functional even for singular covariance.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Grassmann

/-- A nonsingular kernel whose inverse has `G` in its first diagonal block.
Auxiliary black and white variables realize the finite-window covariance (the proof of Lemma 4.2 [`lem:pattern-algebra`]). -/
noncomputable def windowGaussianKernel {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  (Matrix.fromBlocks 0 1 1 (-G)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The explicit inverse of the doubled kernel. -/
noncomputable def windowGaussianInverse {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  (Matrix.fromBlocks G 1 1 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem windowGaussianKernel_mul_inverse {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    windowGaussianKernel G * windowGaussianInverse G = 1 := by
  unfold windowGaussianKernel windowGaussianInverse
  rw [Matrix.submatrix_mul_equiv]
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Nonsingularity holds for every covariance, without a rank premise. -/
theorem windowGaussianKernel_det_ne_zero {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    (windowGaussianKernel G).det ≠ 0 := by
  have h := congrArg Matrix.det (windowGaussianKernel_mul_inverse G)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact fun hz => by simp [hz] at h

theorem windowGaussianKernel_inv {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    (windowGaussianKernel G)⁻¹ = windowGaussianInverse G :=
  Matrix.inv_eq_right_inv (windowGaussianKernel_mul_inverse G)

/-- The inclusion of physical variables into the doubled Gaussian algebra. -/
def windowIndex (n : ℕ) : Fin n ↪ Fin (n + n) :=
  ⟨fun i => finSumFinEquiv (Sum.inl i), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩

/-- Normalized Gaussian Berezin expectation with an arbitrary window covariance.
The argument lives in the doubled exterior algebra; physical insertions use `windowIndex`. -/
noncomputable def windowGaussianExpectation {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (F : Algebra (n + n)) : ℂ :=
  gaussianExpectation (windowGaussianKernel G) (windowGaussianKernel_det_ne_zero G) F

/-- Wick's determinant for arbitrary, possibly singular, covariance, derived from
normalized Berezin integration on the nonsingular doubled kernel. -/
theorem windowGaussianExpectation_wick {n r : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (b u : Fin r ↪ Fin n) :
    windowGaussianExpectation G (List.ofFn fun i =>
      pair (windowIndex n (b i)) (windowIndex n (u i))).prod =
        (Matrix.of fun i j => G (u j) (b i)).det := by
  have h := gaussianExpectation_wick (windowGaussianKernel G)
    (windowGaussianKernel_det_ne_zero G) (b.trans (windowIndex n)) (u.trans (windowIndex n))
  simpa [windowGaussianExpectation, propagator, windowGaussianKernel_inv,
    windowGaussianInverse, windowIndex] using h

/-- The window functional is linear in the inserted Grassmann polynomial. -/
theorem windowGaussianExpectation_sum {n : ℕ} {ι : Type*}
    (G : Matrix (Fin n) (Fin n) ℂ) (s : Finset ι) (F : ι → Algebra (n + n)) :
    windowGaussianExpectation G (∑ i ∈ s, F i) =
      ∑ i ∈ s, windowGaussianExpectation G (F i) := by
  simp [windowGaussianExpectation, gaussianExpectation, Finset.sum_mul, Finset.sum_div]

theorem windowGaussianExpectation_smul {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (F : Algebra (n + n)) :
    windowGaussianExpectation G (c • F) = c * windowGaussianExpectation G F := by
  simp [windowGaussianExpectation, gaussianExpectation, mul_div_assoc]

end TiltedIsing.Impl.Dimers
