-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCarry
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteScale

/-! # Covariance scaling for one contracted jet vertex

At first order the cumulant is linear in the interaction. Rescaling
the covariance by the square of a larger field factor therefore records
the exact number of consumed fields at each coordinate. A contraction
with at least two consumed fields gains the inverse square of that field
factor. The bound is useful with a large valence reserve.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {d : ℕ}

private theorem siteLogCoefficient_one_smul (C : Matrix (Fin d) (Fin d) ℂ)
    (b : ℂ) (Y : Algebra d) :
    siteLogCoefficient C (b • Y) 1 = b • siteLogCoefficient C Y 1 := by
  simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
    externalCovarianceFunctional_doubled]

/-- At order one the two leg counts give the exact covariance dilation
of an individual output coordinate. -/
theorem siteLogCoefficient_one_covarianceScale_coord (C : Matrix (Fin d) (Fin d) ℂ)
    (σ : ℂ) (S V : Finset (Fin (2 * d))) :
    σ^V.card * (monomialBasis d).coord V
      (siteLogCoefficient (σ^2 • C) (monomialBasis d S) 1) =
    σ^S.card * (monomialBasis d).coord V
      (siteLogCoefficient C (monomialBasis d S) 1) := by
  have h := congrArg ((monomialBasis d).coord V)
    (siteLogCoefficient_siteScale C σ (monomialBasis d S) 1)
  rw [siteScale_monomialBasis, siteLogCoefficient_one_smul, map_smul,
    smul_eq_mul, coord_siteScale] at h
  exact h.symm

/-- An output at least two degrees below the input is bounded by the
same coefficient at the enlarged covariance, times the inverse square
of the dilation. -/
theorem norm_siteLogCoefficient_one_coord_le_of_card_gap (C : Matrix (Fin d) (Fin d) ℂ)
    {σ : ℝ} (hσ : 1 ≤ σ) (S V : Finset (Fin (2 * d))) (hgap : V.card + 2 ≤ S.card) :
    ‖(monomialBasis d).coord V (siteLogCoefficient C (monomialBasis d S) 1)‖ ≤
      (σ^2)⁻¹ * ‖(monomialBasis d).coord V
        (siteLogCoefficient ((σ : ℂ)^2 • C) (monomialBasis d S) 1)‖ := by
  have hpos : 0 < σ := zero_lt_one.trans_le hσ
  have h := congrArg norm (siteLogCoefficient_one_covarianceScale_coord C (σ : ℂ) S V)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le] at h
  have hpow := pow_le_pow_right₀ hσ hgap
  rw [pow_add] at hpow
  have hle := mul_le_mul_of_nonneg_right hpow
    (norm_nonneg ((monomialBasis d).coord V (siteLogCoefficient C (monomialBasis d S) 1)))
  rw [← h, mul_assoc] at hle
  have hb := le_of_mul_le_mul_left hle (show 0 < σ^V.card by positivity)
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (by positivity : 0 < σ^2)).mpr (by simpa only [mul_comm] using hb)

end TiltedIsing.Impl.Reference.SiteCluster
