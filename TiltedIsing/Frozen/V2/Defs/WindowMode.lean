-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-
Source-facing declaration of the TiltedIsing formalization.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.PNat.Basic

/-!
# `TiltedIsing.V2.WindowMode`

Source: the paper, Theorem 1, convergence in
`H^{-s}_loc` modulo constants.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- The real periodic Fourier mode `(m, d)` of the window `j`, cut off by `χ j`: cosine for
`d = false`, sine for `d = true`, of frequency `2π m / (4(j+2))`. -/
noncomputable def windowMode (χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℕ)
    (i : (ℤ × ℤ) × Bool) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  χ j u * (if i.2 then Real.sin else Real.cos)
    (2 * Real.pi * ((i.1.1 : ℝ) * u 0 + (i.1.2 : ℝ) * u 1) / (4 * ((j : ℝ) + 2)))

end TiltedIsing.V2

end
