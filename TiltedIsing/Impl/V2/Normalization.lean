-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoefficientRgFullReduction
import all TiltedIsing.Impl.V2.NormalizationApproximation
import all TiltedIsing.Impl.V2.NormalizationFourier
import all TiltedIsing.Impl.V2.NormalizationSpatial
import all TiltedIsing.Impl.Transfer.HmsosSchwartzCellCovariance
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgFourierCovariance

/-! # Fourier normalization for the coefficient RG packages -/

public section

open MeasureTheory Filter Topology
open scoped ComplexConjugate SchwartzMap
open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

namespace TiltedIsing.V2

/-- The anisotropic Fourier covariance on real centered Schwartz tests equals
the pulled-back logarithmic GFF covariance (Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem normalizationPackageV2_1 : NormalizationPackageV2_1 := by
  intro a A L ha hL f g hf hg
  obtain ⟨F, B, hF, hBc, _, hBi, hfb, hFb, hFl, hFm⟩ := normalization_approximation f hf
  obtain ⟨G, C, hG, hCc, ⟨M, hM⟩, hCi, hgb, hGb, hGl, hGm⟩ := normalization_approximation g hg
  have hBC := normalization_spatial_integrable L hBc hCc
    (fun x => (norm_nonneg _).trans (hfb x)) (fun y => (norm_nonneg _).trans (hgb y))
    (by simpa using hBi 0) (by simpa using hCi 0)
    (by simpa using hBi 1) (by simpa using hCi 1) hM
  have hsp := normalization_spatial_dominated L f.continuous g.continuous hfb hgb hBC
  refine ⟨schwartz_fourierProduct_integrable A f g hf hg, hsp.prod_right_ae,
    hsp.integral_prod_left, ?_⟩
  let s := Real.sqrt (a / |LinearMap.det A.toLinearMap|)
  have hcompact (n m : ℕ) :
      diagonalHeightFourierCovariance a A (F n) (G m) =
        (gffCovariance s L (F n) (G m) : ℂ) :=
    diagonalHeightFourierCovariance_eq_gffCovariance a ha.le A L hL
      ⟨F n, (F n).smooth', (hF n).1⟩ ⟨G m, (G m).smooth', (hG m).1⟩ (hF n).2 (hG m).2
  have hfirst (n : ℕ) :
      diagonalHeightFourierCovariance a A (F n) g = (gffCovariance s L (F n) g : ℂ) := by
    have hfourier := normalization_fourier_tendsto_right a A G (F n) g
      (fun m => (hG m).2) (hF n).2 hg (by simpa using hGm 1)
    have hspatial := normalization_spatial_tendsto s L
      (F := fun _ => F n) (G := fun m => G m)
      (fun _ => (F n).continuous) (fun m => (G m).continuous) (F n).continuous g.continuous
      (fun _ => hFb n) hGb (hFb n) hgb (fun _ => tendsto_const_nhds) hGl hBC
    exact tendsto_nhds_unique hfourier
      ((Complex.continuous_ofReal.tendsto _ |>.comp hspatial).congr
        (fun m => (hcompact n m).symm))
  have hfourier := normalization_fourier_tendsto_left a A F f g
    (fun n => (hF n).2) hf hg (by simpa using hFm 1)
  have hspatial := normalization_spatial_tendsto s L
    (F := fun n => F n) (G := fun _ => g)
    (fun n => (F n).continuous) (fun _ => g.continuous) f.continuous g.continuous
    hFb (fun _ => hgb) hfb hgb hFl (fun _ => tendsto_const_nhds) hBC
  exact tendsto_nhds_unique hfourier
    ((Complex.continuous_ofReal.tendsto _ |>.comp hspatial).congr (fun n => (hfirst n).symm))

end TiltedIsing.V2
