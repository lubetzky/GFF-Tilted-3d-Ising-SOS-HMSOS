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
# `TiltedIsing.StarAdj`

Source: the paper, Definition 1.2 [`def:interface-model`], and §2 [`sec:tetris`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- `∗`-adjacency of unit cubes: distinct cubes whose centers are at Euclidean distance at most
`√2`, i.e., cubes sharing a face or an edge (`def:interface-model`). -/
def StarAdj (c c' : ℤ × ℤ × ℤ) : Prop :=
  c ≠ c' ∧ (c.1 - c'.1) ^ 2 + (c.2.1 - c'.2.1) ^ 2 + (c.2.2 - c'.2.2) ^ 2 ≤ 2

end TiltedIsing

end
