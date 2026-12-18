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
# `TiltedIsing.sosHeights`

Source: the paper, `def:sos` and the remark after it, §1 [`sec:intro`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- Rooted `(2+1)`-dimensional SOS height functions on the tilted torus of side `n` with
windings `Θ₁, Θ₂` (`def:sos` and the remark after it): `h : ℤ² → ℤ` with
`h (x + n e₁) = h x - Θ₁` and `h (x + n e₂) = h x - Θ₂`, rooted by `h 0 = 0` since the law is
taken modulo a global vertical shift. -/
def sosHeights (n Θ₁ Θ₂ : ℕ+) : Set (ℤ × ℤ → ℤ) :=
  {h | h (0, 0) = 0 ∧ ∀ x : ℤ × ℤ,
      h (x.1 + ((n : ℕ) : ℤ), x.2) = h x - ((Θ₁ : ℕ) : ℤ) ∧
        h (x.1, x.2 + ((n : ℕ) : ℤ)) = h x - ((Θ₂ : ℕ) : ℤ)}

end TiltedIsing

end
