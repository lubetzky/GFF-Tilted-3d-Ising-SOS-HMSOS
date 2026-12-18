-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraCovariance
import Mathlib.Tactic

/-!
# Completing a window kernel and its covariance simultaneously

For the finite-window clause of the proof of Lemma 4.2 [`lem:pattern-algebra`], an auxiliary block realizes both
the physical edge weights and the prescribed physical covariance. No invertibility
of the restricted physical matrix is needed.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Grassmann

/-- The augmented kernel has physical block `K` and physical inverse block `G`. -/
noncomputable def completedWindowKernel {n : ℕ} (K G : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  (Matrix.fromBlocks K (1 - K * G) 1 (-G)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- The explicit augmented covariance. -/
noncomputable def completedWindowInverse {n : ℕ} (K G : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  (Matrix.fromBlocks G (1 - G * K) 1 (-K)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

theorem completedWindowKernel_mul_inverse {n : ℕ} (K G : Matrix (Fin n) (Fin n) ℂ) :
    completedWindowKernel K G * completedWindowInverse K G = 1 := by
  unfold completedWindowKernel completedWindowInverse
  rw [Matrix.submatrix_mul_equiv]
  have h : Matrix.fromBlocks K (1 - K * G) 1 (-G) *
      Matrix.fromBlocks G (1 - G * K) 1 (-K) = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_sub, Matrix.sub_mul, neg_mul_neg]
    convert Matrix.fromBlocks_one (l := Fin n) (m := Fin n) (α := ℂ) using 1 <;>
      noncomm_ring
  rw [h, Matrix.submatrix_one_equiv]

theorem completedWindowKernel_det_ne_zero {n : ℕ} (K G : Matrix (Fin n) (Fin n) ℂ) :
    (completedWindowKernel K G).det ≠ 0 := by
  have h := congrArg Matrix.det (completedWindowKernel_mul_inverse K G)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact fun hz => by simp [hz] at h

theorem completedWindowKernel_inv {n : ℕ} (K G : Matrix (Fin n) (Fin n) ℂ) :
    (completedWindowKernel K G)⁻¹ = completedWindowInverse K G :=
  Matrix.inv_eq_right_inv (completedWindowKernel_mul_inverse K G)

/-- Physical entries of the augmented kernel are the original edge weights. -/
@[simp] theorem completedWindowKernel_physical {n : ℕ}
    (K G : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    completedWindowKernel K G (windowIndex n i) (windowIndex n j) = K i j := by
  simp [completedWindowKernel, windowIndex]

/-- Physical entries of its inverse are the prescribed covariance. -/
@[simp] theorem completedWindowKernel_inv_physical {n : ℕ}
    (K G : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (completedWindowKernel K G)⁻¹ (windowIndex n i) (windowIndex n j) = G i j := by
  rw [completedWindowKernel_inv]
  simp [completedWindowInverse, windowIndex]

end TiltedIsing.Impl.Dimers
