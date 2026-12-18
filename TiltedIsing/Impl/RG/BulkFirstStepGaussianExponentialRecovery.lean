-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSlowWindowLimit
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Reconstruction of exponential insertions after slow integration

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The Gaussian convolution and exhaustion statements
apply to independently supplied insertions and their actual analytic
exponentials. No inverse of an exponential defines either side.
-/

public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Gaussian convolution commutes with analytic exponential insertion.
Both covariances may be singular, and neither colour map need be injective. -/
theorem firstBulkGaussian_fastSlow_exponential {n d : ℕ}
    (C₀ : Matrix (Fin n) (Fin n) ℂ) (C₁ : Matrix (Fin d) (Fin d) ℂ)
    (B W : Fin n → Fin d → ℂ) (F : Algebra n) :
    gaussianCovarianceFunctional C₁
      (externalCovarianceFunctional C₀
        (NormedSpace.exp (ExteriorAlgebra.map (firstBulkFastSlowMap B W) F))) =
      gaussianCovarianceFunctional (C₀+firstBulkColourPullback C₁ B W)
        (NormedSpace.exp F) := by
  have hm := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ)
    (ExteriorAlgebra.map (firstBulkFastSlowMap B W))
    (ExteriorAlgebra.map (firstBulkFastSlowMap B W)).toLinearMap.continuous_of_finiteDimensional F (by
      simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using
        (edist_lt_top F (0 : Algebra n)))
  rw [← hm]
  exact firstBulkGaussian_fastSlow_convolution C₀ C₁ B W (NormedSpace.exp F)

set_option backward.isDefEq.respectTransparency false in
/-- Exhausting the output windows reconstructs the original free
Gaussian exponential for every fixed physical insertion, including
source insertions, without any covariance invertibility requirement. -/
theorem firstBulkFiniteSlowGaussian_exponential_tendsto {n : ℕ}
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hmargin : 4*D.d.1+max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi)
    (row column : Fin n → ℤ × ℤ) (F : Algebra n) :
    Tendsto (fun S => gaussianCovarianceFunctional
      ((Matrix.of (fun i j => firstIntegrationFastKernel D (column j-row i)))+
        firstBulkFiniteSlowCovariance D ζ row column S) (NormedSpace.exp F)) atTop
      (𝓝 (gaussianCovarianceFunctional
        (Matrix.of (fun i j => freeGreenKernel D.weights (column j-row i))) (NormedSpace.exp F))) :=
  firstBulkFiniteSlowGaussian_tendsto D ζ hd hsep hmargin row column (NormedSpace.exp F)

end TiltedIsing.Impl.RG
