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
public import TiltedIsing.Frozen.Defs.StarAdj
public import TiltedIsing.Frozen.Defs.InPeriodLattice

/-!
# `TiltedIsing.SameSpinComponent`

Source: the paper, Lemma 2.9 [`lem:phase-tree`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- Two cubes lie in the same `∗`-connected spin component of `σ` on the tilted cylinder
(`lem:phase-tree`): in the quotient by the period lattice they are joined by a path of
`∗`-adjacent cubes of equal spin. -/
def SameSpinComponent (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool) (c c' : ℤ × ℤ × ℤ) : Prop :=
  Relation.ReflTransGen
    (fun a b ↦ σ a = σ b ∧ (StarAdj a b ∨ InPeriodLattice n Θ₁ Θ₂ (b - a))) c c'

end TiltedIsing

end
