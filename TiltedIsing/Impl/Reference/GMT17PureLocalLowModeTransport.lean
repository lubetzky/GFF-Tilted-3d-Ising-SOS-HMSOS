-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteLogSeries
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus

/-!
# Signed transport on low modes

An input representative can be changed on discarded frequencies if the
single-shell covariance is supported among the retained frequencies. The
same mask is applied to the external fields. The identity is signed and
holds before any BBF estimate, at each perturbative order of the logarithm.
This is the transport of representatives.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {d e : ℕ}

private theorem diagSub_map (M : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e)
    (Y : Algebra d) :
    diagSub e (ExteriorAlgebra.map M Y) =
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace e →ₗ[ℂ] GeneratorSpace e).prodMap M)
        (ExteriorAlgebra.map (M.prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
          (diagSub d Y)) := by
  have h : (diagSub e).comp (ExteriorAlgebra.map M) =
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace e →ₗ[ℂ] GeneratorSpace e).prodMap M)).comp
        ((ExteriorAlgebra.map (M.prodMap
          (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))).comp (diagSub d)) := by
    simp only [diagSub, ExteriorAlgebra.map_comp_map]
    congr 1
  exact AlgHom.congr_fun h Y

/-- The full colour-linear substitution commutes with taking connected
coefficients, with the covariance pulled back on the integrated block
and the same substitution on the external block. -/
theorem siteLogCoefficient_map (C : Matrix (Fin e) (Fin e) ℂ)
    (B W : Fin d → Fin e → ℂ) (Y : Algebra d) (n : ℕ) :
    siteLogCoefficient C (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) Y) n =
      ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W)
        (siteLogCoefficient (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b) Y n) := by
  simp only [siteLogCoefficient, diagSub_map, map_smul]
  rw [gaussianCovarianceJointCumulant_map_external,
    referenceUV_covarianceCumulant_linear]

/-- The colour-linear map of a diagonal frequency projection. -/
noncomputable def modeMask (S : Finset (Fin d)) (i j : Fin d) : ℂ :=
  if i = j ∧ i ∈ S then 1 else 0

/-- Project both colors onto the retained modes. -/
noncomputable def restrictSiteModes (S : Finset (Fin d)) : Algebra d →ₐ[ℂ] Algebra d :=
  ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap (modeMask S) (modeMask S))

/-- Diagonal covariance is unchanged by the pullback if it is supported
in the retained modes. -/
theorem siteCov_modeMask (S : Finset (Fin d)) (g : Fin d → ℂ)
    (hg : ∀ i ∉ S, g i = 0) :
    siteCov (modeMask S) (modeMask S) g = Matrix.diagonal g := by
  classical
  ext i j
  simp only [siteCov, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S
    · simp [modeMask, hi]
    · simp [modeMask, hi, hg i hi]
  · simp only [modeMask, ite_eq_right hij]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hja : j = a
    · subst a
      simp [hij]
    · simp [hja]

/-- Replacing an input by its low-mode restriction affects only the external
legs of each connected coefficient. -/
theorem siteLogCoefficient_restrictSiteModes (S : Finset (Fin d)) (g : Fin d → ℂ)
    (hg : ∀ i ∉ S, g i = 0) (Y : Algebra d) (n : ℕ) :
    siteLogCoefficient (Matrix.diagonal g) (restrictSiteModes S Y) n =
      restrictSiteModes S (siteLogCoefficient (Matrix.diagonal g) Y n) := by
  unfold restrictSiteModes
  rw [siteLogCoefficient_map]
  change _ = ExteriorAlgebra.map _ (siteLogCoefficient (Matrix.diagonal g) Y n)
  rw [show (Matrix.of fun i j => ∑ a, ∑ b,
    modeMask S i a * Matrix.diagonal g a b * modeMask S j b) = Matrix.diagonal g from
      siteCov_modeMask S g hg]

/-- Two input representatives with the same retained modes give the same
retained connected coefficient. -/
theorem restrictSiteModes_siteLogCoefficient_congr (S : Finset (Fin d)) (g : Fin d → ℂ)
    (hg : ∀ i ∉ S, g i = 0) {Y Z : Algebra d}
    (h : restrictSiteModes S Y = restrictSiteModes S Z) (n : ℕ) :
    restrictSiteModes S (siteLogCoefficient (Matrix.diagonal g) Y n) =
      restrictSiteModes S (siteLogCoefficient (Matrix.diagonal g) Z n) := by
  rw [← siteLogCoefficient_restrictSiteModes S g hg, ← siteLogCoefficient_restrictSiteModes S g hg, h]

/-- When the unprojected connected coefficients are absolutely summable
coordinatewise, the signed restriction also commutes with the full logarithm. -/
theorem siteLogSum_restrictSiteModes_of_summable (S : Finset (Fin d)) (g : Fin d → ℂ)
    (hg : ∀ i ∉ S, g i = 0) (Y : Algebra d)
    (hY : ∀ U, Summable fun n => ‖(monomialBasis d).coord U
      (siteLogCoefficient (Matrix.diagonal g) Y n)‖) :
    siteLogSum (Matrix.diagonal g) (restrictSiteModes S Y) =
      restrictSiteModes S (siteLogSum (Matrix.diagonal g) Y) := by
  unfold siteLogSum
  rw [show siteLogCoefficient (Matrix.diagonal g) (restrictSiteModes S Y) =
    fun n => restrictSiteModes S (siteLogCoefficient (Matrix.diagonal g) Y n) from
      funext fun n => siteLogCoefficient_restrictSiteModes S g hg Y n]
  exact (map_basisTsum (monomialBasis d) (monomialBasis d) (restrictSiteModes S).toLinearMap
    _ hY).symm

/-- A low-mode representative therefore transports the complete connected
series once absolute summability has been established for the two inputs. -/
theorem restrictSiteModes_siteLogSum_congr_of_summable (S : Finset (Fin d)) (g : Fin d → ℂ)
    (hg : ∀ i ∉ S, g i = 0) {Y Z : Algebra d}
    (h : restrictSiteModes S Y = restrictSiteModes S Z)
    (hY : ∀ U, Summable fun n => ‖(monomialBasis d).coord U
      (siteLogCoefficient (Matrix.diagonal g) Y n)‖)
    (hZ : ∀ U, Summable fun n => ‖(monomialBasis d).coord U
      (siteLogCoefficient (Matrix.diagonal g) Z n)‖) :
    restrictSiteModes S (siteLogSum (Matrix.diagonal g) Y) =
      restrictSiteModes S (siteLogSum (Matrix.diagonal g) Z) := by
  rw [← siteLogSum_restrictSiteModes_of_summable S g hg Y hY,
    ← siteLogSum_restrictSiteModes_of_summable S g hg Z hZ, h]

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- Retain all possible integrated modes of shell `k`, including the
frequencies available on subsequent shells. -/
noncomputable def lowShellModes (L : ℝ) (k : ℕ) : Finset (Fin (irDim c0 L)) :=
  Finset.univ.filter fun i => planeNorm (adaptedMode L ((irEquiv c0 L).symm i).1.1) ≤ c0 / 2 ^ k

/-- The support condition for signed transport on the actual reference covariance. -/
theorem shellCovariance_eq_zero_off_lowShellModes (hc : 0 < c0) (L : ℝ) (k : ℕ)
    (z : ℂ) (i : Fin (irDim c0 L)) (hi : i ∉ lowShellModes c0 L k) :
    P.shellCovariance c0 L k z i = 0 := by
  let q := adaptedMode L ((irEquiv c0 L).symm i).1.1
  have hq : c0 / 2 ^ k < planeNorm q := by
    simpa [lowShellModes, q] using hi
  have hq' : c0 ≤ planeNorm ((2 : ℝ) ^ k • q) := by
    rw [planeNorm_smul, abs_of_pos (by positivity)]
    exact ((div_lt_iff₀ (by positivity)).mp hq).le.trans_eq (mul_comm _ _)
  have hzero := P.shellMultiplier_eq_zero_of_le c0 hc 0 z ((irEquiv c0 L).symm i).2 hq'
  unfold shellCovariance
  rw [mul_div_assoc]
  change ((L : ℂ) ^ 2) * P.shellMultiplier c0 k z ((irEquiv c0 L).symm i).2 q = 0
  rw [P.shellMultiplier_scale c0 k z, hzero, mul_zero, mul_zero]

/-- Low-mode equality propagates through every coefficient of the actual shell logarithm. -/
theorem lowShellModes_siteLogCoefficient_congr (hc : 0 < c0) (L : ℝ) (k : ℕ) (z : ℂ)
    {Y Z : Algebra (irDim c0 L)}
    (h : restrictSiteModes (lowShellModes c0 L k) Y = restrictSiteModes (lowShellModes c0 L k) Z)
    (n : ℕ) :
    restrictSiteModes (lowShellModes c0 L k)
      (siteLogCoefficient (Matrix.diagonal (P.shellCovariance c0 L k z)) Y n) =
    restrictSiteModes (lowShellModes c0 L k)
      (siteLogCoefficient (Matrix.diagonal (P.shellCovariance c0 L k z)) Z n) :=
  restrictSiteModes_siteLogCoefficient_congr _ _
    (P.shellCovariance_eq_zero_off_lowShellModes c0 hc L k z) h n

/-- The cutoff at the preceding scale is identically one on the full
retained mode set of the next shell. It can serve as the smooth sampling
multiplier for a representative used in that shell. -/
theorem irCutoff_eq_one_on_lowShellModes_succ (hc : 0 < c0) (L : ℝ) (k : ℕ)
    (i : Fin (irDim c0 L)) (hi : i ∈ lowShellModes c0 L (k + 1)) :
    P.irCutoff c0 k (adaptedMode L ((irEquiv c0 L).symm i).1.1) = 1 := by
  have h := (Finset.mem_filter.mp hi).2
  rw [le_div_iff₀ (by positivity)] at h
  unfold irCutoff irProfile
  apply P.chi.eq_one
  rw [div_le_one hc]
  rw [pow_succ] at h
  nlinarith

end TiltedIsing.Impl.Reference.GMT20Parameters
