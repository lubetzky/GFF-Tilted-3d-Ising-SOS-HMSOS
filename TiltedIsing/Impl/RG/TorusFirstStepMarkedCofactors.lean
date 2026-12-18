-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepWindingComparison
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCofactors
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The complex marked determinant in the first-step comparison

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Keep the cofactor as a determinant while cutting out
an image difference in one entry. The corresponding absolute mass is
taken before summing the entries.
-/

public section
open scoped BigOperators
open MeasureTheory
namespace TiltedIsing.Impl.RG

/-- The actual complex determinant difference is a signed integral over
one marked entry and its Gram minor. A uniform bound on the minors
bounds the absolute integrated family by the entrywise difference. -/
theorem torusFirstStep_markedCofactors_difference
    {n : ℕ} (M M' : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (G : ℝ)
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (i j : Fin (n+1)),
      ‖((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det‖ ≤ G) :
    let A := fun t : ℝ => M + (t : ℂ) • (M' - M)
    let mark := fun (t : ℝ) (i j : Fin (n+1)) => jetGramEntryMark (A t) (M' - M) i j
    M'.det - M.det = (∫ t in (0 : ℝ)..1, ∑ j, ∑ i, mark t i j) ∧
      (∑ j, ∑ i, ∫ t in (0 : ℝ)..1, ‖mark t i j‖) ≤
        G * ∑ j, ∑ i, ‖(M' - M) i j‖ := by
  intro A mark
  have hA (i j : Fin (n+1)) : Continuous (fun t => A t i j) := by
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hm (i j : Fin (n+1)) : Continuous (fun t => mark t i j) := by
    unfold mark jetGramEntryMark
    simp only [Matrix.det_apply', Matrix.submatrix_apply]
    exact continuous_const.mul (continuous_finsetSum _ (fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun a _ => hA _ _)))
  constructor
  · have hder (t : ℝ) : HasDerivAt (fun u => (A u).det) (∑ j, ∑ i, mark t i j) t := by
      rw [show (∑ j, ∑ i, mark t i j) =
          shortMemoryDeterminantVariation (A t) (M' - M) from
        jetGramEntryMark_sum_eq_variation _ _]
      apply shortMemoryDeterminant_hasDerivAt
      intro i j
      simpa only [A, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, id_eq, one_smul] using
        (((hasDerivAt_id t).smul_const ((M' - M) i j)).const_add (M i j))
    have hc : Continuous (fun t => ∑ j, ∑ i, mark t i j) :=
      continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => hm i j
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hc.intervalIntegrable (0 : ℝ) 1)
    have h0 : A 0 = M := by simp [A]
    have h1 : A 1 = M' := by simp [A, add_sub_cancel]
    simpa only [h0, h1] using he.symm
  · simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖mark t i j‖ ≤ G * ‖(M' - M) i j‖ := by
      simp only [mark, jetGramEntryMark, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, mul_comm G]
      exact mul_le_mul_of_nonneg_left (hG t ht i j) (norm_nonneg _)
    calc
      _ ≤ ∫ _t in (0 : ℝ)..1, G * ‖(M' - M) i j‖ :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hm i j).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hbound
      _ = _ := by simp

end TiltedIsing.Impl.RG
