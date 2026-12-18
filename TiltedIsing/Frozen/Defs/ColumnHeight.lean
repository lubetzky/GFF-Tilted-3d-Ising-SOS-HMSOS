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
# `TiltedIsing.columnHeight`

Source: the paper, Definition 1.5 [`def:height-function-in-models`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The column magnetization (`def:height-function-in-models`):
`𝔥(x₁, x₂) = #{x₃ ≥ 0 : σ(x₁,x₂,x₃) = +1} - #{x₃ < 0 : σ(x₁,x₂,x₃) = -1}`. -/
noncomputable def columnHeight (σ : ℤ × ℤ × ℤ → Bool) (x : ℤ × ℤ) : ℤ :=
  ({z : ℤ | 0 ≤ z ∧ σ (x.1, x.2, z) = true}.ncard : ℤ) -
    ({z : ℤ | z < 0 ∧ σ (x.1, x.2, z) = false}.ncard : ℤ)

end TiltedIsing

end
