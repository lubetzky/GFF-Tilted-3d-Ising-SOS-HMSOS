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
# `TiltedIsing.isingEnergy`

Source: the paper, Definition 1.1 [`def:3dIsing`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The Ising energy on the tilted torus (`def:3dIsing`): the number of disagreeing
nearest-neighbour bonds `{c, c + eᵢ}`, each unoriented bond counted once per period through
its representative with `0 ≤ c₁, c₂ < n`. -/
noncomputable def isingEnergy (n : ℕ+) (σ : ℤ × ℤ × ℤ → Bool) : ℕ :=
  Set.ncard {p : (ℤ × ℤ × ℤ) × Fin 3 |
    0 ≤ p.1.1 ∧ p.1.1 < ((n : ℕ) : ℤ) ∧ 0 ≤ p.1.2.1 ∧ p.1.2.1 < ((n : ℕ) : ℤ) ∧
      σ p.1 ≠ σ (p.1 + ![((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1)] p.2)}

end TiltedIsing

end
