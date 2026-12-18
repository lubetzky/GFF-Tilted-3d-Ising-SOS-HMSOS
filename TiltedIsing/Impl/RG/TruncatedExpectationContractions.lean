-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationPolynomial
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-!
# Marked contractions of the Gaussian determinant

The derivatives in source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] act on the actual covariance determinant.
This module proves the algebraic differentiation rule before collecting the
forest terms into connected expectations. Each differentiation deletes a row
and a column, so a contracted occurrence cannot be used again.
-/

public section

open Classical MvPolynomial
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {E I R : Type*} [CommRing R]

/-- Leibniz rule for a finite product, with the differentiated factor singled
out. This does not require invertibility of any polynomial factor. -/
theorem contraction_pderiv_prod [DecidableEq I] (e : E) (s : Finset I)
    (f : I → MvPolynomial E R) :
    pderiv e (∏ i ∈ s, f i) =
      ∑ i ∈ s, pderiv e (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha]
    simp only [Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert]
    · ring
    · exact fun h => ha (Finset.mem_of_mem_erase h)

/-- Differentiating a determinant replaces one column at a time by its
derivative. It is proved from the alternating permutation sum. -/
theorem contraction_pderiv_det_col [Fintype I] [DecidableEq I] (e : E)
    (A : Matrix I I (MvPolynomial E R)) :
    pderiv e A.det =
      ∑ j, (A.updateCol j (fun i => pderiv e (A i j))).det := by
  simp only [Matrix.det_apply', map_sum]
  simp only [show ∀ σ : Equiv.Perm I,
      pderiv e ((↑(Equiv.Perm.sign σ) : MvPolynomial E R) * ∏ i, A (σ i) i) =
        (↑(Equiv.Perm.sign σ) : MvPolynomial E R) *
          pderiv e (∏ i, A (σ i) i) from fun σ => by
    rw [show (↑(Equiv.Perm.sign σ) : MvPolynomial E R) =
      C (↑(Equiv.Perm.sign σ) : R) by simp, pderiv_C_mul]]
  simp only [contraction_pderiv_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  have hu : (fun i => A.updateCol j (fun k => pderiv e (A k j)) (σ i) i) =
      Function.update (fun i => A (σ i) i) j (pderiv e (A (σ j) j)) := by
    funext i
    by_cases hi : i = j <;> simp [hi]
  rw [hu, Finset.prod_update_of_mem (Finset.mem_univ j)]
  simp [Finset.sdiff_singleton_eq_erase]

/-- The row version of the determinant Leibniz rule. -/
theorem contraction_pderiv_det [Fintype I] [DecidableEq I] (e : E)
    (A : Matrix I I (MvPolynomial E R)) :
    pderiv e A.det =
      ∑ i, (A.updateRow i (fun j => pderiv e (A i j))).det := by
  have h := contraction_pderiv_det_col e A.transpose
  rw [Matrix.det_transpose] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.det_transpose (A.updateRow i (fun j => pderiv e (A i j)))]
  congr 1
  ext a b
  simp [Matrix.transpose_apply, Matrix.updateCol_apply, Matrix.updateRow_apply]

/-- The derivative is the sum over a marked black/white contraction, times
the determinant with those two occurrences removed. The cofactor sign is
explicit and no nonsingularity premise is used. -/
theorem contraction_pderiv_det_minor {q : ℕ} (e : E)
    (A : Matrix (Fin (q + 1)) (Fin (q + 1)) (MvPolynomial E R)) :
    pderiv e A.det =
      ∑ i, ∑ j, (-1 : MvPolynomial E R) ^ (i.val + j.val) *
        pderiv e (A i j) * (A.submatrix i.succAbove j.succAbove).det := by
  rw [contraction_pderiv_det]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.det_succ_row _ i]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.updateRow_self]
  congr 1
  congr 1
  ext a b
  simp [Matrix.submatrix_apply, Matrix.updateRow_apply, Fin.succAbove_ne]

end TiltedIsing.Impl.RG
