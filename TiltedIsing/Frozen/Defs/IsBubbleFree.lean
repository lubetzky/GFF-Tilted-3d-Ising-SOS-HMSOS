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
public import TiltedIsing.Frozen.Defs.StarAdj
public import TiltedIsing.Frozen.Defs.InBottomSlab
public import TiltedIsing.Frozen.Defs.InTopSlab

/-!
# `TiltedIsing.IsBubbleFree`

Source: the paper, Definition 1.2 [`def:interface-model`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The no-bubble condition of the Ising Interface model (`def:interface-model`): every `+1`
cube is joined to the bottom slab by a path of `∗`-adjacent `+1` cubes, and every `-1` cube is
joined to the top slab by a path of `∗`-adjacent `-1` cubes. -/
def IsBubbleFree (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool) : Prop :=
  ∀ c : ℤ × ℤ × ℤ, ∃ c' : ℤ × ℤ × ℤ,
    Relation.ReflTransGen (fun a b ↦ StarAdj a b ∧ σ b = σ c) c c' ∧
      (if σ c = true then InBottomSlab n Θ₁ Θ₂ M c' else InTopSlab n Θ₁ Θ₂ M c')

end TiltedIsing

end
