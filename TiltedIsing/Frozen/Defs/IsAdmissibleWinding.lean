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
# `TiltedIsing.IsAdmissibleWinding`

Source: the paper, Definition 1.1 [`def:3dIsing`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- An admissible winding sequence approaching the slope `(θ₁, θ₂)` (`def:3dIsing`): to every
torus side `n ≥ 1` it assigns positive integer windings `Θ n = (Θ₁(n), Θ₂(n))` with
`Θᵢ(n) / n → θᵢ`. -/
def IsAdmissibleWinding (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) : Prop :=
  Tendsto (fun n : ℕ+ ↦ (((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ)) atTop (𝓝 θ₁) ∧
    Tendsto (fun n : ℕ+ ↦ (((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ)) atTop (𝓝 θ₂)

end TiltedIsing

end
