-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowConditionalAssembly
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Scalar readout from finite momentum probes

The slope in the critical normalization is obtained from divided
differences of the actual quadratic symbol on momenta approaching zero.
-/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- Values at the origin and arbitrarily small nonzero probes suffice
to identify the derivative of two differentiable quadratic symbols. -/
theorem criticalSlope_eq_of_finiteMomentumProbes
    {f g : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0))
    (hzero : f 0 = g 0) (he : ∀ᶠ N in atTop, f (u N) = g (u N)) :
    deriv f 0 = deriv g 0 := by
  have hF := hf.hasDerivAt.tendsto_slope.comp hu
  have hG := hg.hasDerivAt.tendsto_slope.comp hu
  have hs : (slope f 0 ∘ u) =ᶠ[atTop] (slope g 0 ∘ u) := by
    filter_upwards [he] with N hN
    simp [Function.comp_def, slope, hzero, hN]
  exact tendsto_nhds_unique (hF.congr' hs) hG

/-- The slope comparison also works for finite-size errors that are
little-o of the probe displacement. A winding bound can be used here
after division by the momentum spacing. -/
theorem criticalSlope_eq_of_approximateFiniteMomentumProbes
    {f g : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0))
    (hzero : f 0 = g 0)
    (herr : Tendsto (fun N => ‖f (u N) - g (u N)‖ / |u N|) atTop (𝓝 0)) :
    deriv f 0 = deriv g 0 := by
  have hF := hf.hasDerivAt.tendsto_slope.comp hu
  have hG := hg.hasDerivAt.tendsto_slope.comp hu
  have hlim := (hF.sub hG).norm
  have he (N : ℕ) :
      ‖(slope f 0 ∘ u) N - (slope g 0 ∘ u) N‖ =
        ‖f (u N) - g (u N)‖ / |u N| := by
    simp only [Function.comp_apply, slope, sub_zero, vsub_eq_sub, hzero, ← smul_sub,
      sub_sub_sub_cancel_right, norm_smul, norm_inv, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact tendsto_nhds_unique hlim (herr.congr fun N => (he N).symm)

/-- Equal finite-volume quadratic probes give the same reference scalar
in causal and outer units, provided the two limiting symbols have the
asserted differentiability at the origin. -/
theorem criticalReferenceScalarReadout_eq_of_finiteMomentumProbes
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U V : JetKernel D.shell.p)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0)) :
    let f := fun t : ℝ =>
      U.symbol 1 (jetQuadraticLabels 0) (fun _ => t • jetMomentumBasis 0)
    let g := fun t : ℝ =>
      V.symbol 1 (jetQuadraticLabels 0) (fun _ => t • jetMomentumBasis 0)
    DifferentiableAt ℝ f 0 → DifferentiableAt ℝ g 0 →
    f 0 = g 0 → (∀ᶠ N in atTop, f (u N) = g (u N)) →
    criticalReferenceScalarReadout (criticalHalfCutoff D) j U =
      criticalReferenceScalarReadout D j V := by
  dsimp only
  intro hf hg hzero he
  let f := fun t : ℝ => U.symbol 1 (jetQuadraticLabels 0) (fun _ => t • jetMomentumBasis 0)
  let g := fun t : ℝ => V.symbol 1 (jetQuadraticLabels 0) (fun _ => t • jetMomentumBasis 0)
  change (deriv f 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)).re =
    (deriv g 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)).re
  rw [criticalSlope_eq_of_finiteMomentumProbes (f := f) (g := g) hf hg u hu hzero he]

end TiltedIsing.Impl.RG
