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
# `TiltedIsing.InBottomSlab`

Source: the paper, Definition 1.1 [`def:3dIsing`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The cube with lower corner `c ∈ ℤ³` (center `c + (½,½,½)`) lies in the bottom slab of fixed
`+1` spins: its center satisfies `x₃ < -M - (Θ₁ x₁ + Θ₂ x₂) / n` (`def:3dIsing`). -/
def InBottomSlab (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (c : ℤ × ℤ × ℤ) : Prop :=
  (c.2.2 : ℝ) + 1 / 2 <
    -(M : ℝ) - ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))

end TiltedIsing

end
