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
public import TiltedIsing.Frozen.Defs.PlaquetteAdj
public import TiltedIsing.Frozen.Defs.InPeriodLattice

/-!
# `TiltedIsing.SamePlaquetteComponent`

Source: the paper, Lemma 2.9 [`lem:phase-tree`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- Two disagreement bonds of `σ` lie in the same edge-connected plaquette component on the
tilted cylinder (`lem:phase-tree`): in the quotient by the period lattice they are joined by a
chain of disagreement plaquettes, consecutive ones sharing an edge. -/
def SamePlaquetteComponent (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (b b' : (ℤ × ℤ × ℤ) × Fin 3) : Prop :=
  Relation.ReflTransGen
    (fun a a' ↦ σ a.1 ≠ σ (a.1 + unitVec a.2) ∧ σ a'.1 ≠ σ (a'.1 + unitVec a'.2) ∧
      (PlaquetteAdj a a' ∨ (a'.2 = a.2 ∧ InPeriodLattice n Θ₁ Θ₂ (a'.1 - a.1)))) b b'

end TiltedIsing

end
