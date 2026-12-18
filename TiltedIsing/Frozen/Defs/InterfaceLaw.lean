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
public import TiltedIsing.Frozen.Defs.GibbsLaw
public import TiltedIsing.Frozen.Defs.TiltedConfigs
public import TiltedIsing.Frozen.Defs.IsBubbleFree
public import TiltedIsing.Frozen.Defs.IsingEnergy
public import TiltedIsing.Frozen.Defs.ColumnHeight

/-!
# `TiltedIsing.interfaceLaw`

Source: the paper, Definition 1.2 [`def:interface-model`], and Definition 1.5 [`def:height-function-in-models`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The law of the rooted column height `x ↦ 𝔥(x) - 𝔥(0)` in the Ising Interface model on the
tilted torus with height cutoff `M` (`def:interface-model`). -/
noncomputable def interfaceLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : Measure (ℤ × ℤ → ℤ) :=
  gibbsLaw {σ ∈ tiltedConfigs n Θ₁ Θ₂ M | IsBubbleFree n Θ₁ Θ₂ M σ}
    (fun σ ↦ (isingEnergy n σ : ℝ)) (fun σ x ↦ columnHeight σ x - columnHeight σ (0, 0)) β

end TiltedIsing

end
