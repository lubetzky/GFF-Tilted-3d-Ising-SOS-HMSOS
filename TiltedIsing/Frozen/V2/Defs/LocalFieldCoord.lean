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
public import TiltedIsing.Frozen.V2.Defs.LocalField

/-!
# `TiltedIsing.V2.LocalFieldCoord`

Source: the paper, Theorem 1, convergence in
`H^{-s}_loc` modulo constants.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- The `(j, i)` coordinate of a local field. -/
noncomputable def LocalField.coord {s : ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (z : LocalField s χ) (j : ℕ) (i : (ℤ × ℤ) × Bool) : ℝ :=
  (Subtype.val z j : lp (fun _ : (ℤ × ℤ) × Bool => ℝ) 2) i

end TiltedIsing.V2

end
