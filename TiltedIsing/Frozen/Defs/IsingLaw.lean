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
public import TiltedIsing.Frozen.Defs.GibbsLaw
public import TiltedIsing.Frozen.Defs.TiltedConfigs
public import TiltedIsing.Frozen.Defs.IsingEnergy
public import TiltedIsing.Frozen.Defs.ColumnHeight
public import TiltedIsing.Frozen.Defs.IsingErasure

/-!
# `TiltedIsing.isingLaw`

Source: the paper, `def:3dIsing` (Definition 1.1 [`def:3dIsing`], `eq:ising-height-cutoff`), `def:height-function-in-models` (Definition 1.5 [`def:height-function-in-models`]), `def:ising-erasure` (Definition 2.16 [`def:ising-erasure`]).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The law of the rooted height `x ↦ 𝔥(x) - 𝔥(0)` of the erased interface in the 3D Ising model
on the tilted torus with joint cutoff `M_n = ⌈e^{n²}⌉` (`def:3dIsing`, `eq:ising-height-cutoff`,
`def:height-function-in-models`, `def:ising-erasure`): the Gibbs law over all configurations of
`tiltedConfigs`, observed through the column height of `ℰ(σ)`. -/
noncomputable def isingLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : Measure (ℤ × ℤ → ℤ) :=
  gibbsLaw (Set.univ : Set (tiltedConfigs n Θ₁ Θ₂ ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊))
    (fun σ ↦ (isingEnergy n σ.1 : ℝ))
    (fun σ x ↦ columnHeight (isingErasure n Θ₁ Θ₂ _ σ) x -
      columnHeight (isingErasure n Θ₁ Θ₂ _ σ) (0, 0)) β

end TiltedIsing

end
