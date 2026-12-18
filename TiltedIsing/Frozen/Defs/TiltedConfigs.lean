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
public import TiltedIsing.Frozen.Defs.InBottomSlab
public import TiltedIsing.Frozen.Defs.InTopSlab

/-!
# `TiltedIsing.tiltedConfigs`

Source: the paper, Definition 1.1 [`def:3dIsing`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- Spin configurations of the 3D Ising model on the tilted torus `T_n` with windings `Θ₁, Θ₂`
and height cutoff `M` (`def:3dIsing`). Cubes are indexed by their lower corners and
`σ c = true` means spin `+1`. The configuration is invariant under the translations
`(n, 0, -Θ₁)` and `(0, n, -Θ₂)`, is `+1` on the bottom slab and `-1` on the top slab. -/
def tiltedConfigs (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : Set (ℤ × ℤ × ℤ → Bool) :=
  {σ | (∀ c : ℤ × ℤ × ℤ,
      σ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = σ c ∧
        σ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = σ c) ∧
    (∀ c, InBottomSlab n Θ₁ Θ₂ M c → σ c = true) ∧
    (∀ c, InTopSlab n Θ₁ Θ₂ M c → σ c = false)}

end TiltedIsing

end
