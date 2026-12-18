-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianProduct
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Exponential moments of the finite Gaussian Sobolev cost -/

public section

open MeasureTheory ProbabilityTheory

namespace TiltedIsing.Impl.RG

/-- Exact exponential moment of a standard Gaussian square below the integrability threshold. -/
theorem referenceLattice_integral_gaussianReal_exp_mul_sq (t : ℝ) (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 1) ∧
      (∫ x : ℝ, Real.exp (t * x ^ 2) ∂gaussianReal 0 1) =
        (Real.sqrt (1 - 2 * t))⁻¹ := by
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ (by norm_num),
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, hpdf]
    exact (integrable_exp_neg_mul_sq (sub_pos.mpr ht)).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
    simp_rw [hpdf]
    rw [integral_const_mul, integral_gaussian]
    have hp := Real.pi_pos
    have hd : 0 < 1 / 2 - t := sub_pos.mpr ht
    have hq : 0 < 1 - 2 * t := by linarith
    have hπ : 0 < 2 * Real.pi := by positivity
    have hr : Real.pi / (1 / 2 - t) = (2 * Real.pi) / (1 - 2 * t) := by
      field_simp
    rw [hr, Real.sqrt_div hπ.le, ← mul_div_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hπ),
      one_div]

/-- On a fixed fraction of the integrability disc, the one-coordinate cost is bounded by an
exponential linear in its weight. -/
theorem referenceLattice_gaussianReal_exp_mul_sq_le (t : ℝ)
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1 / 4) :
    (∫ x : ℝ, Real.exp (t * x ^ 2) ∂gaussianReal 0 1) ≤ Real.exp (2 * t) := by
  have hd : 0 < 1 - 2 * t := by linarith
  have hp : 0 < (Real.sqrt (1 - 2 * t))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hd)
  rw [(referenceLattice_integral_gaussianReal_exp_mul_sq t (by linarith)).2,
    ← Real.exp_log hp, Real.exp_le_exp, Real.log_inv, Real.log_sqrt hd.le]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [Real.log_inv] at hlog
  have hquot : (1 - 2 * t)⁻¹ - 1 ≤ 4 * t := by
    rw [← one_div, div_sub_one (ne_of_gt hd), div_le_iff₀ hd]
    nlinarith [mul_nonneg h₀ (show 0 ≤ 1 / 4 - t by linarith)]
  linarith

/-- The Gaussian product cost depends on the sum of coordinate weights. The hypothesis on
the maximum coordinate weight sets a common exponential-moment radius. -/
theorem referenceLatticeWardGaussian_integral_exp_weighted_sq_le
    {ι : Type*} [Fintype ι] (t : ι → ℝ) (h₀ : ∀ i, 0 ≤ t i) (h₁ : ∀ i, t i ≤ 1 / 4) :
    let f := fun x : ι → ℝ => Real.exp (∑ i, t i * x i ^ 2)
    Integrable f (referenceLatticeWardGaussianMeasure ι) ∧
      (∫ x, f x ∂referenceLatticeWardGaussianMeasure ι) ≤ Real.exp (2 * ∑ i, t i) := by
  intro f
  let g := fun (i : ι) (x : ℝ) => Real.exp (t i * x ^ 2)
  have hf : f = fun x => ∏ i, g i (x i) := by
    funext x
    exact Real.exp_sum _ _
  have hg (i : ι) : Integrable (g i) (gaussianReal 0 1) :=
    (referenceLattice_integral_gaussianReal_exp_mul_sq _ (by linarith [h₁ i])).1
  rw [hf]
  refine ⟨Integrable.fintype_prod hg, ?_⟩
  unfold referenceLatticeWardGaussianMeasure
  rw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) g,
    Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    (fun i _ => referenceLattice_gaussianReal_exp_mul_sq_le _ (h₀ i) (h₁ i))

end TiltedIsing.Impl.RG
