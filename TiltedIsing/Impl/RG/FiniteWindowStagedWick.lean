-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationCovarianceFunctional
import Mathlib.Tactic

/-! # The Gaussian functional of black and white linear forms is a determinant

For linear combinations `ξ_s = Σ_a x_s(a) ψ_a` of black generators and `ξ̄_t = Σ_a y_t(a) ψ̄_a`
of white generators, the diagonal-covariance Gaussian functional of `ξ_1 ⋯ ξ_r ξ̄_1 ⋯ ξ̄_r` is
`pairNormalization r * det [Σ_a x_s(a) g_a y_t(a)]_{s,t}` (Wick's theorem in determinant form; the
black and white words are separated, so no reordering sign occurs). This is the multilinear
extension of `gaussianCovarianceFunctional_colourWord` (repository). -/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Multilinear expansion of a determinant whose rows are linear combinations of given rows. -/
theorem det_of_sum_rows {r n : ℕ} (c : Fin r → Fin n → ℂ) (R : Fin n → Fin r → ℂ) :
    (Matrix.of fun s t : Fin r => ∑ a, c s a * R a t).det =
      ∑ b : Fin r → Fin n, (∏ s, c s (b s)) * (Matrix.of fun s t : Fin r => R (b s) t).det := by
  have h := (Matrix.detRowAlternating (R := ℂ) (n := Fin r)).toMultilinearMap.map_sum
    (fun (s : Fin r) (a : Fin n) => c s a • R a)
  simp only [AlternatingMap.coe_multilinearMap] at h
  have e : ∀ M : Matrix (Fin r) (Fin r) ℂ, M.det = Matrix.detRowAlternating (R := ℂ) (n := Fin r) M :=
    fun M => rfl
  have h1 : (Matrix.of fun s t : Fin r => ∑ a, c s a * R a t) = fun s => ∑ a, c s a • R a := by
    funext s t
    simp [Finset.sum_apply]
  rw [e, h1, h]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h2 := (Matrix.detRowAlternating (R := ℂ) (n := Fin r)).toMultilinearMap.map_smul_univ
    (fun s => c s (b s)) (fun s => R (b s))
  simp only [AlternatingMap.coe_multilinearMap] at h2
  exact h2

/-- **Wick's theorem in determinant form for linear forms** (PROVEN). -/
theorem gaussianCovarianceFunctional_linearWord {n r : ℕ} (g : Fin n → ℂ)
    (x y : Fin r → Fin n → ℂ) :
    gaussianCovarianceFunctional (Matrix.diagonal g)
      (ExteriorAlgebra.ιMulti ℂ r (fun s => ∑ a, x s a • blackVector a) *
        ExteriorAlgebra.ιMulti ℂ r (fun t => ∑ a, y t a • whiteVector a)) =
      pairNormalization r * (Matrix.of fun s t : Fin r => ∑ a, x s a * g a * y t a).det := by
  -- expand the black and white words multilinearly
  have hB : ExteriorAlgebra.ιMulti ℂ r (fun s => ∑ a, x s a • blackVector a) =
      ∑ b : Fin r → Fin n, (∏ s, x s (b s)) • ExteriorAlgebra.ιMulti ℂ r (fun s => blackVector (b s)) := by
    have h := (ExteriorAlgebra.ιMulti ℂ r).toMultilinearMap.map_sum
      (fun (s : Fin r) (a : Fin n) => x s a • blackVector a)
    refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
    exact (ExteriorAlgebra.ιMulti ℂ r).toMultilinearMap.map_smul_univ _ _
  have hW : ExteriorAlgebra.ιMulti ℂ r (fun t => ∑ a, y t a • whiteVector a) =
      ∑ w : Fin r → Fin n, (∏ t, y t (w t)) • ExteriorAlgebra.ιMulti ℂ r (fun t => whiteVector (w t)) := by
    have h := (ExteriorAlgebra.ιMulti ℂ r).toMultilinearMap.map_sum
      (fun (t : Fin r) (a : Fin n) => y t a • whiteVector a)
    refine h.trans (Finset.sum_congr rfl fun w _ => ?_)
    exact (ExteriorAlgebra.ιMulti ℂ r).toMultilinearMap.map_smul_univ _ _
  rw [hB, hW, Finset.sum_mul_sum]
  simp only [map_sum]
  have hterm : ∀ (b w : Fin r → Fin n),
      gaussianCovarianceFunctional (Matrix.diagonal g)
        (((∏ s, x s (b s)) • ExteriorAlgebra.ιMulti ℂ r (fun s => blackVector (b s))) *
          ((∏ t, y t (w t)) • ExteriorAlgebra.ιMulti ℂ r (fun t => whiteVector (w t)))) =
      (∏ s, x s (b s)) * (∏ t, y t (w t)) * (pairNormalization r *
        ((Matrix.diagonal g).submatrix b w).det) := by
    intro b w
    rw [smul_mul_smul_comm, map_smul]
    have := gaussianCovarianceFunctional_colourWord (Matrix.diagonal g) b w
    simp only [gaussianColourWord, Function.comp_def] at this
    rw [this, smul_eq_mul]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w _ => hterm b w]
  -- the determinant side
  have hM : (Matrix.of fun s t : Fin r => ∑ a, x s a * g a * y t a) =
      Matrix.of fun s t : Fin r => ∑ a, x s a * (g a * y t a) := by
    funext s t; simp only [Matrix.of_apply, mul_assoc]
  have hN : ∀ b : Fin r → Fin n,
      (Matrix.of fun s t : Fin r => g (b s) * y t (b s)).det =
        ∑ w : Fin r → Fin n, (∏ t, y t (w t)) * ((Matrix.diagonal g).submatrix b w).det := by
    intro b
    rw [← Matrix.det_transpose]
    have hT : Matrix.transpose (Matrix.of fun s t : Fin r => g (b s) * y t (b s)) =
        Matrix.of fun t s : Fin r => ∑ a', y t a' * (Matrix.diagonal g (b s) a') := by
      funext t s
      simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    rw [hT, det_of_sum_rows y (fun a' s => Matrix.diagonal g (b s) a')]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    rw [← Matrix.det_transpose]
    rfl
  rw [hM, det_of_sum_rows x (fun a t => g a * y t a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hN b, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- **Unbalanced linear words have zero expectation** (PROVEN). -/
theorem gaussianCovarianceFunctional_linearWord_unbalanced {n r q : ℕ} (g : Fin n → ℂ)
    (x : Fin r → Fin n → ℂ) (y : Fin q → Fin n → ℂ) (hrq : r ≠ q) :
    gaussianCovarianceFunctional (Matrix.diagonal g)
      (ExteriorAlgebra.ιMulti ℂ r (fun s => ∑ a, x s a • blackVector a) *
        ExteriorAlgebra.ιMulti ℂ q (fun t => ∑ a, y t a • whiteVector a)) = 0 := by
  have hB : ExteriorAlgebra.ιMulti ℂ r (fun s => ∑ a, x s a • blackVector a) =
      ∑ b : Fin r → Fin n, (∏ s, x s (b s)) • ExteriorAlgebra.ιMulti ℂ r (fun s => blackVector (b s)) := by
    have h := (ExteriorAlgebra.ιMulti ℂ r).toMultilinearMap.map_sum
      (fun (s : Fin r) (a : Fin n) => x s a • blackVector a)
    refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
    exact (ExteriorAlgebra.ιMulti ℂ r).toMultilinearMap.map_smul_univ _ _
  have hW : ExteriorAlgebra.ιMulti ℂ q (fun t => ∑ a, y t a • whiteVector a) =
      ∑ w : Fin q → Fin n, (∏ t, y t (w t)) • ExteriorAlgebra.ιMulti ℂ q (fun t => whiteVector (w t)) := by
    have h := (ExteriorAlgebra.ιMulti ℂ q).toMultilinearMap.map_sum
      (fun (t : Fin q) (a : Fin n) => y t a • whiteVector a)
    refine h.trans (Finset.sum_congr rfl fun w _ => ?_)
    exact (ExteriorAlgebra.ιMulti ℂ q).toMultilinearMap.map_smul_univ _ _
  rw [hB, hW, Finset.sum_mul_sum]
  simp only [map_sum]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun w _ => ?_
  rw [smul_mul_smul_comm, map_smul]
  have := gaussianCovarianceFunctional_unbalanced (Matrix.diagonal g) b w hrq
  simp only [gaussianColourWord, Function.comp_def] at this
  rw [this, smul_zero]

end TiltedIsing.Impl.RG
