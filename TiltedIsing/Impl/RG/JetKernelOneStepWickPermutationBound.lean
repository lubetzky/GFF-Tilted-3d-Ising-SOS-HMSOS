-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickFubini
public import TiltedIsing.Impl.RG.JetKernelOneStepMajorant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Absolute Wick permutation bounds

A fixed connected matching can be isolated by erasing every other
matrix entry. The sparse matrix has Gram rows of the same norm bound.
Its BBF tree-line products are dominated by those of the original matrix.
This yields the summability needed for a finite Wick expansion before
the marked-input Fubini interchange.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Deleting covariance entries can only decrease the modulus of
every fixed history product, including after all row/column deletions. -/
private theorem history_norm_mono {r q : ℕ} (c : ContractionHistory q r)
    (C D : Matrix (Fin q) (Fin q) ℂ) (h : ∀ i j, ‖C i j‖ ≤ ‖D i j‖) :
    ‖contractionCovarianceProduct C c‖ ≤ ‖contractionCovarianceProduct D c‖ := by
  induction r generalizing q with
  | zero => simp [contractionCovarianceProduct]
  | succ r ih =>
    cases q with
    | zero => exact nomatch c
    | succ q =>
      rcases c with ⟨i, j, c⟩
      simp only [contractionCovarianceProduct, norm_mul]
      exact mul_le_mul (h i j) (ih c _ _ (fun u v => h (i.succAbove u) (j.succAbove v)))
        (norm_nonneg _) (norm_nonneg _)

/-- Each connected Wick coefficient is dominated by the same positive
BBF majorant used for the complete cumulant. -/
theorem jetKernelOneStep_wickPermutation_le_majorant
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin q) (Fin q) ℂ) (R : ℝ) (hR : 0 < R)
    (hC : ∀ i j, ‖C i j‖ ≤ R ^ 2) (σ : Equiv.Perm (Fin q)) :
    ‖if (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ then
        gaussianMomentCoefficient C σ else 0‖ ≤ jetKernelOneStepWickMajorant a C R := by
  let D : Matrix (Fin q) (Fin q) ℂ := fun i j => if i = σ j then C i j else 0
  have hDC (i j : Fin q) : ‖D i j‖ ≤ ‖C i j‖ := by
    simp only [D]
    split_ifs <;> simp
  let u := fun i : Fin q => EuclideanSpace.single i (R : ℂ)
  let v := fun j : Fin q => EuclideanSpace.single (σ j) (C (σ j) j / (R : ℂ))
  have hgram (i j : Fin q) : D i j = ⟪u i, v j⟫_ℂ := by
    rw [EuclideanSpace.inner_single_left]
    change (if i = σ j then C i j else 0) =
      star (R : ℂ) * (EuclideanSpace.single (σ j) (C (σ j) j / (R : ℂ))) i
    simp only [Complex.star_def, Complex.conj_ofReal, PiLp.single_apply]
    by_cases hij : i = σ j
    · subst i
      simp only [if_true]
      have hRn : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      field_simp
    · have hji := Ne.symm hij
      simp [hij, hji]
  have hu (i : Fin q) : ‖u i‖ ≤ R := by
    simp [u, PiLp.norm_single, Real.norm_of_nonneg hR.le]
  have hv (j : Fin q) : ‖v j‖ ≤ R := by
    change ‖EuclideanSpace.single (σ j) (C (σ j) j / (R : ℂ))‖ ≤ R
    rw [PiLp.norm_single, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      div_le_iff₀ hR, ← pow_two]
    exact hC _ _
  have hsame : gaussianMomentCoefficient D σ = gaussianMomentCoefficient C σ := by
    simp [gaussianMomentCoefficient, D]
  have hother (τ : Equiv.Perm (Fin q)) (hne : τ ≠ σ) :
      gaussianMomentCoefficient D τ = 0 := by
    have hex : ∃ j, τ j ≠ σ j := by
      by_contra! hh
      exact hne (Equiv.ext hh)
    obtain ⟨j, hj⟩ := hex
    unfold gaussianMomentCoefficient
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [D, hj]), mul_zero]
  have hselected :
      renormalizedVertexCumulant a D =
        a.wickSign *
          (if (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ then
            gaussianMomentCoefficient C σ else 0) := by
    rw [jetKernelOneStep_cumulant_eq_wick_graph_sum a heven]
    congr 1
    rw [Finset.sum_eq_single σ]
    · rw [hsame]
    · intro τ _ hne
      simp [hother τ hne]
    · simp
  obtain ⟨sg, hsg⟩ := a.wickSign_is_unit_sign
  have hsign : ‖a.wickSign‖ = 1 := by
    rw [hsg]
    rcases Int.isUnit_iff.mp sg.isUnit with hh | hh <;> simp [hh]
  have hnorm := jetKernelOneStep_cumulant_le_majorant a heven D u v R hR.le hgram hu hv
  rw [hselected, norm_mul, hsign, one_mul] at hnorm
  apply hnorm.trans
  unfold jetKernelOneStepWickMajorant
  apply Finset.sum_le_sum
  intro S _
  apply Finset.sum_le_sum
  intro c _
  exact mul_le_mul_of_nonneg_right (history_norm_mono c D C hDC) (pow_nonneg hR.le _)

end TiltedIsing.Impl.RG
