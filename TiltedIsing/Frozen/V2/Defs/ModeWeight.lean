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
# `TiltedIsing.V2.ModeWeight`

Source: the paper, Theorem 1, convergence in
`H^{-s}_loc` modulo constants.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- The Sobolev weight `(1 + |m|²)^{-s/2}`. -/
noncomputable def modeWeight (s : ℝ) (m : ℤ × ℤ) : ℝ :=
  (1 + (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) ^ (-s / 2)

end TiltedIsing.V2

end
