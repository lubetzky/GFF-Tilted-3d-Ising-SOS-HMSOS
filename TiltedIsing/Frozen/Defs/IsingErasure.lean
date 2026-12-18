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
public import TiltedIsing.Frozen.Erasure.ExistsUnique
public import TiltedIsing.Frozen.Defs.TiltedConfigs

/-!
# `TiltedIsing.isingErasure`

Source: the paper, Definition 2.16 [`def:ising-erasure`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The surface erasure `ℰ(σ)` of `def:ising-erasure`: the binary configuration with
disagreement set `F_*` and occupied lower end. -/
noncomputable def isingErasure (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : tiltedConfigs n Θ₁ Θ₂ M) :
    ℤ × ℤ × ℤ → Bool :=
  Classical.choose (erasure_existsUnique n Θ₁ Θ₂ M σ)

end TiltedIsing

end
