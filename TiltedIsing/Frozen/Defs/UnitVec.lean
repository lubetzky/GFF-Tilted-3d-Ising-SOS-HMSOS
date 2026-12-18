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
# `TiltedIsing.unitVec`

Source: the paper, the proof of Lemma 2.9 [`lem:phase-tree`] (bonds and plaquettes).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The unit vectors `e₁, e₂, e₃` of `ℤ³`. The bond `(c, i)` joins the cubes `c` and `c + eᵢ`
(cubes are indexed by their lower corners); its dual plaquette is their common face. -/
def unitVec : Fin 3 → ℤ × ℤ × ℤ :=
  ![((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1)]

end TiltedIsing

end
