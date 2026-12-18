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
# `TiltedIsing.V2.IsWindowCutoff`

Source: the paper, Theorem 1, convergence in
`H^{-s}_loc` modulo constants.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- Window cutoffs: `χ j` is smooth, equal to one on the box `[-(j+1), j+1]²`, and its closed
support lies inside the open period box `(-2(j+2), 2(j+2))²`. -/
def IsWindowCutoff (χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ j : ℕ, ContDiff ℝ ∞ (χ j) ∧
    (∀ u, (∀ i, |u i| ≤ (j : ℝ) + 1) → χ j u = 1) ∧
    tsupport (χ j) ⊆ {u | ∀ i, |u i| < 2 * ((j : ℝ) + 2)}

end TiltedIsing.V2

end
