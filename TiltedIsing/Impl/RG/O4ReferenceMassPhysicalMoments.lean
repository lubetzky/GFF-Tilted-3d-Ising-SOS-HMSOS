-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassWickMoments
public import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusComparison
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # Physical Gaussian Wick moments at the matching scale

§5.7.1 [`sec:sharp-source-flow`]. The periodized smooth potential used in the
marked and unmarked moments has the transported physical width. The
ordinary vacuum uses the exterior augmentation on the same carrier.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

/-- The spatial Fourier coefficients used by the signed S5
comparison. The positive determinant sets the actual physical width. -/
@[expose] noncomputable def o4SpatialGaussianFourier (D : AdaptedInfraredCutoffData)
    (L : ℝ) (hL : 0 < L) (hΔ : 0 < o4Det D) : (ℤ × ℤ) → ℂ :=
  let s := D.shell.dStar.val
  let w := s / Real.sqrt (o4Det D)
  let T := Real.sqrt (o4Det D) * L
  let hw := div_pos D.shell.dStar.property (Real.sqrt_pos.mpr hΔ)
  let hT := mul_pos (Real.sqrt_pos.mpr hΔ) hL
  letI : Fact (0 < w*T) := ⟨mul_pos hw hT⟩
  referenceUV_potentialFourier (w*T) (referencePlanar_widthTorusPotential T w hT hw)

/-- Reversing the momenta of a pair, as required by the spatial
colour order, leaves the radial transfer unchanged. -/
theorem o4SpatialGaussianFourier_transfer (D : AdaptedInfraredCutoffData)
    (L : ℝ) (hL : 0 < L) (hΔ : 0 < o4Det D) (u d : ℤ × ℤ) :
    o4SpatialGaussianFourier D L hL hΔ (d-u) =
      (Real.exp (-(planeNorm (adaptedMode L u - adaptedMode L d))^2 / (4 * o4Det D)) : ℂ) := by
  have h := o4GaussianTransfer_eq_widthTorusFourier D L hL hΔ d u
  dsimp only at h
  unfold o4SpatialGaussianFourier
  rw [h]
  have hnorm (x y : ℝ × ℝ) : planeNorm (x-y) = planeNorm (y-x) := by
    unfold planeNorm
    simp only [Prod.fst_sub, Prod.snd_sub]
    congr 1
    ring
  rw [hnorm (adaptedMode L d) (adaptedMode L u)]

/-- The exterior transport preserves the vacuum coordinate for every
finite S5 weight, regardless of its supported modes. -/
theorem o4SpatialUVExteriorMap_scalarPart (D : AdaptedInfraredCutoffData)
    (N : ℕ) (L : ℝ) (hL : 0 < L)
    (X : Alg (irDim (o4UVRadius D N) L)) :
    ExteriorAlgebra.algebraMapInv (o4SpatialUVExteriorMap D N L hL X) = scalarPart X := by
  rw [TwoBlock.scalarPart_eq_algebraMapInv]
  let F := o4SpatialUVExteriorMap D N L hL
  have he : ExteriorAlgebra.algebraMapInv.comp F = ExteriorAlgebra.algebraMapInv := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    simp [F, o4SpatialUVExteriorMap, o4FourierExteriorMap, ExteriorAlgebra.algebraMapInv]
  exact AlgHom.congr_fun he X

/-- The unmarked S5 vacuum at each bare coupling order is the scalar
part of the ordinary signed Wick moment on the matching torus. -/
theorem o4GaussianUVVacuumMoment_eq_spatial (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (hΔ : 0 < o4Det D)
    (g : ℝ) (N : ℕ) (L : ℝ) (hL : 0 < L) (k : ℕ) :
    let S := D.shell.dStar.val * L
    let hS := mul_pos D.shell.dStar.property hL
    let C := -referenceUV_bandCovariance S hS 0 N N
    let U := referenceDensityTorusInteraction S hS N ((g / o4Det D : ℝ) : ℂ)
      (o4SpatialGaussianFourier D L hL hΔ)
    scalarPart (partialWick (o4GaussianUVCovariance D N L)
      (substitute (o4GaussianVertex D g N L ^ k))) =
      ExteriorAlgebra.algebraMapInv
        (externalCovarianceFunctional C (SiteCluster.diagSub _ (U^k))) := by
  intro S hS C U
  rw [← o4SpatialUVExteriorMap_scalarPart D N L hL,
    o4SpatialUVExteriorMap_ordinaryMoment D hχ g N L hL k _
      (o4SpatialGaussianFourier_transfer D L hL hΔ)]

/-- The actual finite one-source Wick moment, at the Gaussian and
for independent chiralities, before reading its ordered coefficient. -/
theorem o4GaussianUVMassMoment_eq_spatial (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (hΔ : 0 < o4Det D)
    (g : ℝ) (N : ℕ) (L : ℝ) (hL : 0 < L) (a : O4SourceLabel) (k : ℕ) :
    let s := D.shell.dStar.val
    let S := s*L
    let hS := mul_pos D.shell.dStar.property hL
    let C := -referenceUV_bandCovariance S hS 0 N N
    let A := o4SpatialUVExteriorMap D N L hL
    let U := referenceDensityTorusInteraction S hS N ((g / o4Det D : ℝ) : ℂ)
      (o4SpatialGaussianFourier D L hL hΔ)
    let J := ((S : ℂ)^2) • referenceUV_bilinearFourier S hS N
      (o4SpatialChirality a.2) (o4SpatialChirality a.1) 0
    A (partialWick (o4GaussianUVCovariance D N L)
      (substitute (o4GaussianVertex D g N L ^ k * o4UnitBilinear (o4UVRadius D N) L a))) =
      (s : ℂ)⁻¹ • externalCovarianceFunctional C (SiteCluster.diagSub _ (U^k * J)) :=
  o4SpatialUVExteriorMap_massMoment D hχ g N L hL a k (o4SpatialGaussianFourier D L hL hΔ)
    (o4SpatialGaussianFourier_transfer D L hL hΔ)

end TiltedIsing.Impl.RG
