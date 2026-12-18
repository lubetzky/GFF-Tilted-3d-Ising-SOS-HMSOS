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
public import TiltedIsing.Frozen.Defs.UnitVec

/-!
# `TiltedIsing.PlaquetteAdj`

Source: the paper, Lemma 2.9 [`lem:phase-tree`]; the proof of Lemma 2.9 [`lem:phase-tree`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- Two bonds whose dual plaquettes share an edge (`lem:phase-tree`): distinct bonds among the
four bonds `(c, i)`, `(c, j)`, `(c + eⱼ, i)`, `(c + eᵢ, j)` of one elementary square of `ℤ³`. -/
def PlaquetteAdj (b b' : (ℤ × ℤ × ℤ) × Fin 3) : Prop :=
  b ≠ b' ∧ ∃ (c : ℤ × ℤ × ℤ) (i j : Fin 3), i ≠ j ∧
    (b = (c, i) ∨ b = (c, j) ∨ b = (c + unitVec j, i) ∨ b = (c + unitVec i, j)) ∧
    (b' = (c, i) ∨ b' = (c, j) ∨ b' = (c + unitVec j, i) ∨ b' = (c + unitVec i, j))

end TiltedIsing

end
