-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemoryDeterminantDerivative
import Mathlib.Tactic

/-! # Individual Gram marks and differentiated endpoint activities

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. The positive sum is taken after
retaining the cofactor of each marked entry as a determinant.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- One marked entry, including its signed cofactor, in a nonempty Gram matrix. -/
@[expose] noncomputable def jetGramEntryMark {n : ℕ}
    (M dM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (i j : Fin (n + 1)) : ℂ :=
  (-1) ^ (i.val + j.val) * dM i j * (M.submatrix i.succAbove j.succAbove).det

/-- Column replacement equals the sum over individual entry marks. -/
theorem jetGramEntryMark_sum_eq_variation {n : ℕ}
    (M dM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (∑ j, ∑ i, jetGramEntryMark M dM i j) = shortMemoryDeterminantVariation M dM := by
  unfold shortMemoryDeterminantVariation
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.det_succ_column _ j]
  apply Finset.sum_congr rfl
  intro i _
  have hm : (M.updateCol j (fun i => dM i j)).submatrix i.succAbove j.succAbove =
      M.submatrix i.succAbove j.succAbove := by
    ext a b
    simp [Matrix.submatrix_apply, Matrix.updateCol_apply, Fin.succAbove_ne]
  simp only [jetGramEntryMark, Matrix.updateCol_self, hm]

/-- The norm sum pays for a marked entry by the norm of its own
differentiated propagator and the independent Gram minor for that entry. -/
theorem jetGramEntryMark_sum_norm_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : Fin (n + 1) → H) (dM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (∑ j, ∑ i, ‖jetGramEntryMark (Matrix.of fun i j => inner ℂ (A i) (B j)) dM i j‖) ≤
      ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), ‖dM i j‖ *
        ((∏ a : Fin n, ‖A (i.succAbove a)‖) * ∏ b : Fin n, ‖B (j.succAbove b)‖) := by
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  rw [jetGramEntryMark, norm_mul, norm_mul, norm_pow]
  simp only [norm_neg, norm_one, one_pow, one_mul]
  exact mul_le_mul_of_nonneg_left
    (shortMemory_gram_minor_bound A B i.succAbove j.succAbove) (norm_nonneg _)

/-- Differentiating the remaining activities while keeping an existing
propagator mark fixed replaces exactly one activity in each summand. -/
theorem jetMarkedActivities_hasDerivAt {ι : Type*} (s : Finset ι)
    (activity : ι → ℂ → ℂ) (dactivity : ι → ℂ) (θ mark : ℂ)
    (ha : ∀ i ∈ s, HasDerivAt (activity i) (dactivity i) θ) :
    HasDerivAt (fun t => mark * ∏ i ∈ s, activity i t)
      (mark * ∑ i ∈ s, (∏ j ∈ s.erase i, activity j θ) * dactivity i) θ := by
  simpa only [smul_eq_mul] using (HasDerivAt.fun_finsetProd ha).const_mul mark

/-- The positive derivative sum retains the propagator mark's own
bound and replaces the bound of the differentiated activity by its
derivative bound. -/
theorem jetMarkedActivities_sum_norm_le {ι : Type*} (s : Finset ι)
    (activity dactivity : ι → ℂ) (a da : ι → ℝ) (mark : ℂ) (m : ℝ)
    (hm : ‖mark‖ ≤ m) (ha : ∀ i ∈ s, ‖activity i‖ ≤ a i)
    (hda : ∀ i ∈ s, ‖dactivity i‖ ≤ da i) :
    (∑ i ∈ s, ‖mark * ((∏ j ∈ s.erase i, activity j) * dactivity i)‖) ≤
      ∑ i ∈ s, m * ((∏ j ∈ s.erase i, a j) * da i) := by
  apply Finset.sum_le_sum
  intro i hi
  simp only [norm_mul, norm_prod]
  refine mul_le_mul hm (mul_le_mul ?_ (hda i hi) (norm_nonneg _) ?_) (by positivity)
    ((norm_nonneg _).trans hm)
  · exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j hj => ha j (Finset.mem_of_mem_erase hj))
  · exact Finset.prod_nonneg (fun j hj => (norm_nonneg _).trans (ha j (Finset.mem_of_mem_erase hj)))

end TiltedIsing.Impl.RG
