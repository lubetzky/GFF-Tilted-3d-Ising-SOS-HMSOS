-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-
Source-facing declaration of the TiltedIsing formalization.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Basic

/-!
# `TiltedIsing.gffCovariance`

Source: the paper, Corollary 5.57 [`cor:height-covariance-limit`]; the proof of Corollary 5.57 [`cor:height-covariance-limit`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The covariance `s² ∫∫ f(x) g(y) G(Lx, Ly) dx dy` of `s · GFF ∘ L`, where
`G(u, v) = -(2π)⁻¹ log |u - v|` is the covariance kernel of the full-plane GFF with Fourier
covariance `|p|⁻²` (`cor:height-covariance-limit`). -/
noncomputable def gffCovariance (s : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  s ^ 2 * ∫ x, ∫ y, f x * g y * (-(2 * Real.pi)⁻¹ * Real.log ‖L x - L y‖)

end TiltedIsing

end
