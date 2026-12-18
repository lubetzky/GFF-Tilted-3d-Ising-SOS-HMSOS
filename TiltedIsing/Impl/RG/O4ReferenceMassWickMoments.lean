-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassQuarticTransport
import Mathlib.Tactic

/-! # Wick moments of the matching-scale S5 mass source

§5.7.1 [`sec:sharp-source-flow`]. The finite signed Wick weights
with (k) bulk vertices and one unit bilinear are taken on the same
Fourier carrier as the spatial expansion at period (s_0 L).
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

/-- At every order the actual S5 marked moment transports to the signed
torus moment. The inverted matching scale belongs to the source alone. -/
theorem o4SpatialUVExteriorMap_massMoment (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (g : ℝ) (N : ℕ) (L : ℝ) (hL : 0 < L)
    (a : O4SourceLabel) (k : ℕ) (v : (ℤ × ℤ) → ℂ)
    (hv : ∀ (u d : ℤ × ℤ), v (d-u) =
      (Real.exp (-(planeNorm (adaptedMode L u - adaptedMode L d))^2 / (4 * o4Det D)) : ℂ)) :
    let s := D.shell.dStar.val
    let S := s*L
    let hS := mul_pos D.shell.dStar.property hL
    let C := -referenceUV_bandCovariance S hS 0 N N
    let A := o4SpatialUVExteriorMap D N L hL
    let U := referenceDensityTorusInteraction S hS N ((g / o4Det D : ℝ) : ℂ) v
    let J := ((S : ℂ)^2) • referenceUV_bilinearFourier S hS N
      (o4SpatialChirality a.2) (o4SpatialChirality a.1) 0
    A (partialWick (o4GaussianUVCovariance D N L)
      (substitute (o4GaussianVertex D g N L ^ k * o4UnitBilinear (o4UVRadius D N) L a))) =
      (s : ℂ)⁻¹ • externalCovarianceFunctional C (SiteCluster.diagSub _ (U^k * J)) := by
  intro s S hS C A U J
  rw [o4SpatialUVExteriorMap_partialWick D hχ N L hL]
  let X := o4GaussianVertex D g N L
  let Y := o4UnitBilinear (o4UVRadius D N) L a
  have hU : A X = U := o4SpatialUVExteriorMap_vertex D g N L hL v hv
  have hJ : A Y = (s : ℂ)⁻¹ • J := by
    exact (o4SpatialUVExteriorMap_unitBilinear D N L hL a).trans (smul_smul (s : ℂ)⁻¹ ((S : ℂ)^2) _).symm
  change externalCovarianceFunctional C (SiteCluster.diagSub _ (A (X^k * Y))) = _
  rw [map_mul A, map_pow A, hU, hJ, mul_smul_comm, map_smul, map_smul]

/-- The same change of variables transports the ordinary vacuum
moments without an inserted-source factor. -/
theorem o4SpatialUVExteriorMap_ordinaryMoment (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (g : ℝ) (N : ℕ) (L : ℝ) (hL : 0 < L)
    (k : ℕ) (v : (ℤ × ℤ) → ℂ)
    (hv : ∀ (u d : ℤ × ℤ), v (d-u) =
      (Real.exp (-(planeNorm (adaptedMode L u - adaptedMode L d))^2 / (4 * o4Det D)) : ℂ)) :
    let S := D.shell.dStar.val * L
    let hS := mul_pos D.shell.dStar.property hL
    let C := -referenceUV_bandCovariance S hS 0 N N
    let A := o4SpatialUVExteriorMap D N L hL
    let U := referenceDensityTorusInteraction S hS N ((g / o4Det D : ℝ) : ℂ) v
    A (partialWick (o4GaussianUVCovariance D N L) (substitute (o4GaussianVertex D g N L ^ k))) =
      externalCovarianceFunctional C (SiteCluster.diagSub _ (U^k)) := by
  intro S hS C A U
  rw [o4SpatialUVExteriorMap_partialWick D hχ N L hL]
  let X := o4GaussianVertex D g N L
  have hU : A X = U := o4SpatialUVExteriorMap_vertex D g N L hL v hv
  change externalCovarianceFunctional C (SiteCluster.diagSub _ (A (X^k))) = _
  rw [map_pow A, hU]

end TiltedIsing.Impl.RG
