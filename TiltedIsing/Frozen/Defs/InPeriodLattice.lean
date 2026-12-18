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
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# `TiltedIsing.InPeriodLattice`

Source: the paper, Definition 1.1 [`def:3dIsing`] (period translations).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- `v` lies in the period lattice `Γ = ⟨(n, 0, -Θ₁), (0, n, -Θ₂)⟩` of the tilted torus
(`def:3dIsing`). -/
def InPeriodLattice (n Θ₁ Θ₂ : ℕ+) (v : ℤ × ℤ × ℤ) : Prop :=
  ∃ a b : ℤ, v = (a * ((n : ℕ) : ℤ), b * ((n : ℕ) : ℤ),
    -(a * ((Θ₁ : ℕ) : ℤ)) - b * ((Θ₂ : ℕ) : ℤ))

end TiltedIsing

end
