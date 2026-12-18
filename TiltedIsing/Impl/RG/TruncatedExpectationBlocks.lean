-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationReplica
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Gaussian replica blocks with unequal colour counts

The factorization step in the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] must also cover blocks whose
integrated submonomials are unbalanced. Here the black and white occurrence
maps are independent. An unbalanced block makes the replica determinant
zero. In the balanced case we construct a matching of the two occurrence
fibres and factor the determinant, keeping its actual permutation sign.
These are algebraic factorization lemmas, not assumptions on the cumulant.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

/-- The covariance with contractions between distinct blocks set to zero,
as in the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Black and white block labels may differ. -/
@[expose] noncomputable def gaussianBlockMatrix (b w : I → A)
    (C : Matrix I I ℂ) : Matrix I I ℂ := by
  classical
  exact fun i j => if b i = w j then C i j else 0

/-- A colour-compatible pairing induces a bijection on each block's
occurrences. This requires no balance assumption: balance is a consequence. -/
@[expose] def gaussianBlockFiberEquiv (b w : I → A) (τ : Equiv.Perm I)
    (hτ : ∀ i, b (τ i) = w i) (a : A) :
    {i // w i = a} ≃ {i // b i = a} where
  toFun i := ⟨τ i, (hτ i).trans i.property⟩
  invFun i := ⟨τ.symm i, by rw [← hτ, τ.apply_symm_apply]; exact i.property⟩
  left_inv i := by ext; exact τ.symm_apply_apply i
  right_inv i := by ext; exact τ.apply_symm_apply i

omit [DecidableEq I] [Fintype A] in
/-- There is a block-compatible complete contraction exactly when every
block has equal black and white occurrence counts. -/
theorem gaussianBlock_matching_iff (b w : I → A) :
    (∃ τ : Equiv.Perm I, ∀ i, b (τ i) = w i) ↔
      ∀ a, Fintype.card {i // b i = a} = Fintype.card {i // w i = a} := by
  constructor
  · rintro ⟨τ, hτ⟩ a
    exact (Fintype.card_congr (gaussianBlockFiberEquiv b w τ hτ a)).symm
  · intro h
    let e : ∀ a, {i // w i = a} ≃ {i // b i = a} :=
      fun a => Fintype.equivOfCardEq (h a).symm
    exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

omit [Fintype A] in
/-- If one partition block is unbalanced, its actual replica Wick
determinant vanishes. This includes odd integrated blocks. -/
theorem gaussianBlock_det_eq_zero_of_unbalanced (b w : I → A)
    (C : Matrix I I ℂ) (a : A)
    (ha : Fintype.card {i // b i = a} ≠ Fintype.card {i // w i = a}) :
    (gaussianBlockMatrix b w C).det = 0 := by
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro τ _
  have hn : ¬ ∀ i, b (τ i) = w i := by
    intro hτ
    exact ha ((gaussianBlock_matching_iff b w).mp ⟨τ, hτ⟩ a)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hz : ∏ j, gaussianBlockMatrix b w C (τ j) j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gaussianBlockMatrix, hi])
  rw [hz, mul_zero]

/-- In the balanced case, group the white occurrences by block and match
the black rows to them. The row-permutation sign is retained explicitly;
there is no silent sign assumption on odd integrated submonomials. -/
theorem gaussianBlock_det_factorization [LinearOrder A] (b w : I → A) (C : Matrix I I ℂ)
    (τ : Equiv.Perm I) (hτ : ∀ i, b (τ i) = w i) :
    (gaussianBlockMatrix b w C).det = (τ.sign : ℂ) *
      ∏ a : A, (C.submatrix
        (fun i : {i // w i = a} => τ i) (fun j : {i // w i = a} => j)).det := by
  let M := (gaussianBlockMatrix b w C).submatrix τ id
  have ht : M.BlockTriangular w := by
    intro i j hij
    simp only [M, Matrix.submatrix_apply, id_eq, gaussianBlockMatrix, hτ]
    exact ite_eq_right (ne_of_lt hij).symm
  have hb := ht.det_fintype
  have he (a : A) : M.toSquareBlock w a =
      C.submatrix (fun i : {i // w i = a} => τ i)
        (fun j : {i // w i = a} => j) := by
    ext i j
    simp [M, Matrix.toSquareBlock_def, gaussianBlockMatrix, hτ, i.property, j.property]
  simp_rw [he] at hb
  have hp := Matrix.det_permute τ (gaussianBlockMatrix b w C)
  change M.det = _ at hp
  have hs : (τ.sign : ℂ) * (τ.sign : ℂ) = 1 := by
    norm_cast
    simp
  calc
    _ = (τ.sign : ℂ) * M.det := by rw [hp, ← mul_assoc, hs, one_mul]
    _ = _ := by rw [hb]

/-- A replica partition is exactly block masking with labels in its
quotient. This connects the block lemmas to the replica projection. -/
theorem gaussianReplicaMatrix_eq_blockMatrix {V : Type*} [Fintype V]
    (P : Setoid V) {q : ℕ} (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) :
    gaussianReplicaMatrix P b w C =
      gaussianBlockMatrix (fun i => Quotient.mk P (b i))
        (fun i => Quotient.mk P (w i)) C := by
  ext i j
  simp only [gaussianReplicaMatrix, gaussianBlockMatrix, Quotient.eq]

end TiltedIsing.Impl.RG
