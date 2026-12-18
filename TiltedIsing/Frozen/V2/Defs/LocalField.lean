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
public import TiltedIsing.Frozen.V2.Defs.WindowArrays

/-!
# `TiltedIsing.V2.LocalField`

Source: the paper, Theorem 1, convergence in
`H^{-s}_loc` modulo constants.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- The local `H^{-s}` field space for the window family `χ`: the closure, in the product of the
window `ℓ²` spaces, of the weighted mode arrays `(1+|m|²)^{-s/2} ∫ (windowMode χ j i) g` of
smooth compactly supported functions `g`. -/
def LocalField (s : ℝ) (χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) : Type :=
  {z : WindowArrays // z ∈ closure {z : WindowArrays | ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ j i, z j i = modeWeight s i.1 * ∫ u, windowMode χ j i u * g u}}

end TiltedIsing.V2

end
