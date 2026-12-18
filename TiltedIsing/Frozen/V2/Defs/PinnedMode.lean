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
public import TiltedIsing.Frozen.V2.Defs.WindowMode
public import TiltedIsing.Frozen.V2.Defs.ModeWeight

/-!
# `TiltedIsing.V2.PinnedMode`

Source: the paper, Theorem 1, convergence in
`H^{-s}_loc` modulo constants.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- The `ψ`-pinned weighted mode `(1+|m|²)^{-s/2} (b - (∫ b) ψ)`, `b = windowMode χ j i`; for a
unit-integral `ψ` it has integral zero, so the GFF modulo constants pairs with it. -/
noncomputable def pinnedMode (s : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℕ) (i : (ℤ × ℤ) × Bool)
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  modeWeight s i.1 * (windowMode χ j i u - (∫ v, windowMode χ j i v) * ψ u)

end TiltedIsing.V2

end
