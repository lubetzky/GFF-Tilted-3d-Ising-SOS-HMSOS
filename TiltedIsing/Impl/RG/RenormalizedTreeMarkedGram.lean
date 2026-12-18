-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemoryVertexAmplitudes
import Mathlib.Tactic

/-!
# Residual Gram determinants with several differentiated columns

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Nested dual remainders differentiate the coupled test,
including its residual determinant. A differentiated column need not have
the undifferentiated Gram representation. Expanding only marked columns
retains Gram–Hadamard for every remaining minor. In particular the loss is
the falling factorial in the number of marks, rather than a factorial in
the unmarked determinant degree.

This is an ingredient for the recursive comparison, not a declaration of
the short-memory node. No estimate on a contracted child is assumed here.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Arbitrarily marked columns cost one entry bound and one choice of a
row per mark. All unmarked columns retain their actual unit Gram vectors
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`], also needed for the nested R in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedMarkedGram_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (left right : Fin n → H) (S : Finset (Fin n)) (b : ℝ)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hmarked : ∀ i j, j ∈ S → ‖A i j‖ ≤ b)
    (hgram : ∀ i j, j ∉ S → A i j = inner ℂ (left i) (right j)) :
    ‖A.det‖ ≤ (n.descFactorial S.card : ℝ) * b ^ S.card := by
  induction n with
  | zero =>
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      simp [hS]
  | succ n ih =>
      by_cases hS : S = ∅
      · subst S
        have he : A = Matrix.of (fun i j => inner ℂ (left i) (right j)) := by
          ext i j
          exact hgram i j (by simp)
        simpa [he] using shortMemory_normalized_gram_det_le_one left right hl hr
      · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        let S' : Finset (Fin n) := Finset.univ.filter (fun k => j.succAbove k ∈ S)
        have hcard : S.card = S'.card + 1 := by
          have hc := Fin.sum_univ_succAbove (fun k => if k ∈ S then (1 : ℕ) else 0) j
          simpa [S', hj, Finset.sum_boole, Nat.add_comm] using hc
        have hb : 0 ≤ b := (norm_nonneg (A j j)).trans (hmarked j j hj)
        have hminor (i : Fin (n + 1)) :
            ‖(A.submatrix i.succAbove j.succAbove).det‖ ≤
              (n.descFactorial S'.card : ℝ) * b ^ S'.card := by
          apply ih (A.submatrix i.succAbove j.succAbove)
            (left ∘ i.succAbove) (right ∘ j.succAbove) S'
          · exact fun k => hl _
          · exact fun k => hr _
          · intro k l hmem
            exact hmarked _ _ (Finset.mem_filter.mp hmem).2
          · intro k l hmem
            exact hgram _ _ (by simpa [S'] using hmem)
        rw [Matrix.det_succ_column A j]
        calc
          _ ≤ ∑ i : Fin (n + 1),
              ‖(-1 : ℂ) ^ (i.val + j.val) * A i j *
                (A.submatrix i.succAbove j.succAbove).det‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin (n + 1), b *
              ((n.descFactorial S'.card : ℝ) * b ^ S'.card) := by
            apply Finset.sum_le_sum
            intro i _
            simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            exact mul_le_mul (hmarked i j hj) (hminor i) (norm_nonneg _) hb
          _ = ((n + 1).descFactorial S.card : ℝ) * b ^ S.card := by
            rw [hcard, Nat.succ_descFactorial_succ, pow_succ]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            ring

/-- A polynomial loss in the residual degree suffices for any fixed
number of marks. There is no factorial in the unmarked degree. -/
theorem renormalizedMarkedGram_polynomial_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (left right : Fin n → H) (S : Finset (Fin n)) (b : ℝ) (hb : 0 ≤ b)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hmarked : ∀ i j, j ∈ S → ‖A i j‖ ≤ b)
    (hgram : ∀ i j, j ∉ S → A i j = inner ℂ (left i) (right j)) :
    ‖A.det‖ ≤ (n : ℝ) ^ S.card * b ^ S.card := by
  apply (renormalizedMarkedGram_bound n A left right S b hl hr hmarked hgram).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
  exact_mod_cast Nat.descFactorial_le_pow n S.card

end TiltedIsing.Impl.RG
