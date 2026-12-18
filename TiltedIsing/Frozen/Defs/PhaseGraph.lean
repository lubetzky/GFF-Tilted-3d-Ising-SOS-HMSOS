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
public import TiltedIsing.Frozen.Defs.SameSpinComponent
public import TiltedIsing.Frozen.Defs.UnitVec

/-!
# `TiltedIsing.phaseGraph`

Source: the paper, Lemma 2.9 [`lem:phase-tree`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The phase graph of `σ` (`lem:phase-tree`), on its spin components: two spin components are
adjacent when a disagreement plaquette separates a cube of one from a cube of the other. The
source graph has one edge per plaquette component; this simple graph records adjacency, and
`phaseTree_wellDefined` shows that no two plaquette components join the same pair. -/
def phaseGraph (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool) :
    SimpleGraph (Quot (SameSpinComponent n Θ₁ Θ₂ σ)) :=
  SimpleGraph.fromRel fun C C' ↦ ∃ (c : ℤ × ℤ × ℤ) (i : Fin 3),
    σ c ≠ σ (c + unitVec i) ∧ Quot.mk _ c = C ∧ Quot.mk _ (c + unitVec i) = C'

end TiltedIsing

end
