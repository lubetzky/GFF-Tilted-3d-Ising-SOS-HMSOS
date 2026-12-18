-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesCarriers
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Differentiated Gram determinants in the tree bound

The internal minor estimate used in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The derivative matrix
need not have the same Gram representation as the undifferentiated matrix.
Expanding one marked column leaves minors of the original Gram matrix.
No invertibility or nonvanishing-vector assumption is used.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- First variation of a determinant: mark precisely one column, including
all possible columns (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def shortMemoryDeterminantVariation {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ j, (A.updateCol j (fun i => B i j)).det

/-- Leibniz differentiation is the marked-column sum. This identity also
handles the empty determinant, whose derivative is zero. -/
theorem shortMemoryDeterminant_hasDerivAt {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (hA : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t) :
    HasDerivAt (fun s => (A s).det) (shortMemoryDeterminantVariation (A t) B) t := by
  have hp (σ : Equiv.Perm (Fin n)) :=
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => hA (σ i) i)).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hp σ)
  simp only [smul_eq_mul] at hs
  have he : shortMemoryDeterminantVariation (A t) B =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, A t (σ j) j) * B (σ i) i := by
    unfold shortMemoryDeterminantVariation
    simp only [Matrix.det_apply']
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Matrix.updateCol_apply, ↓reduceIte]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [Matrix.updateCol_apply, (Finset.mem_erase.mp hj).1]
  rw [he]
  simpa only [Matrix.det_apply'] using hs

/-- Every square minor obeys Gram–Hadamard; row and column deletions are
independent. In particular, this bounds every cofactor used by a derivative.
-/
theorem shortMemory_gram_minor_bound
    {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (left right : Fin n → H) (rows cols : Fin m → Fin n) :
    ‖((Matrix.of fun i j => inner ℂ (left i) (right j)).submatrix rows cols).det‖ ≤
      (∏ i, ‖left (rows i)‖) * ∏ j, ‖right (cols j)‖ :=
  gramHadamardNode m (left ∘ rows) (right ∘ cols)

/-- A column marked by an arbitrary differentiated covariance has a bound
in terms of the original Gram minors, without differentiating Gram vectors.
-/
theorem shortMemory_gram_marked_column_bound
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (left right : Fin (n + 1) → H) (b : Fin (n + 1) → ℂ)
    (j : Fin (n + 1)) :
    ‖((Matrix.of fun i k => inner ℂ (left i) (right k)).updateCol j b).det‖ ≤
      ∑ i : Fin (n + 1), ‖b i‖ *
        ((∏ a : Fin n, ‖left (i.succAbove a)‖) *
          ∏ a : Fin n, ‖right (j.succAbove a)‖) := by
  rw [Matrix.det_succ_column _ j]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hm : ((Matrix.of fun i k => inner ℂ (left i) (right k)).updateCol j b).submatrix
      i.succAbove j.succAbove =
      (Matrix.of fun i k => inner ℂ (left i) (right k)).submatrix
        i.succAbove j.succAbove := by
    ext a c
    simp [Matrix.submatrix_apply, Matrix.updateCol_apply, Fin.succAbove_ne]
  rw [norm_mul, norm_mul, norm_pow]
  simp only [norm_neg, norm_one, one_pow, one_mul, Matrix.updateCol_self, hm]
  exact mul_le_mul_of_nonneg_left
    (shortMemory_gram_minor_bound left right i.succAbove j.succAbove) (norm_nonneg _)

/-- The determinant derivative is paid by one differentiated covariance
entry and undifferentiated Gram minors, in every matrix size. -/
theorem shortMemory_gram_determinant_derivative_bound
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (left right : Fin (n + 1) → H)
    (A : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t)
    (hgram : A t = Matrix.of fun i j => inner ℂ (left i) (right j)) :
    ‖deriv (fun s => (A s).det) t‖ ≤
      ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), ‖B i j‖ *
        ((∏ a : Fin n, ‖left (i.succAbove a)‖) *
          ∏ a : Fin n, ‖right (j.succAbove a)‖) := by
  rw [(shortMemoryDeterminant_hasDerivAt A B t hA).deriv, hgram]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun j _ =>
    shortMemory_gram_marked_column_bound left right (fun i => B i j) j

end TiltedIsing.Impl.RG
