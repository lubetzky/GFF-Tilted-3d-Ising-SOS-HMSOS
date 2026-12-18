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
# `TiltedIsing.V2.WindowArrays`

Source: the paper, Theorem 1, convergence in
`H^{-s}_loc` modulo constants.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- The ambient countable product of `ℓ²` arrays of real mode coefficients, one array per
window. -/
abbrev WindowArrays := ℕ → lp (fun _ : (ℤ × ℤ) × Bool => ℝ) 2

end TiltedIsing.V2

end
