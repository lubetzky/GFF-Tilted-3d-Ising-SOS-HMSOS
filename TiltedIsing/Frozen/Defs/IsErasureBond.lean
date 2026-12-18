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
public import TiltedIsing.Frozen.Defs.ErasureMiddleEdge
public import TiltedIsing.Frozen.Defs.UnitVec
public import TiltedIsing.Frozen.Defs.SamePlaquetteComponent

/-!
# `TiltedIsing.IsErasureBond`

Source: the paper, Definition 2.16 [`def:ising-erasure`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The bonds of the end-separating plaquette component `F_*` of `def:ising-erasure`: the
disagreement bonds in the plaquette component of a disagreement bond whose two cubes lie in the
two spin components of the middle edge. -/
def IsErasureBond (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : tiltedConfigs n Θ₁ Θ₂ M)
    (b' : (ℤ × ℤ × ℤ) × Fin 3) : Prop :=
  ∃ b : (ℤ × ℤ × ℤ) × Fin 3, σ.1 b.1 ≠ σ.1 (b.1 + unitVec b.2) ∧
    ((Quot.mk _ b.1, Quot.mk _ (b.1 + unitVec b.2)) = erasureMiddleEdge n Θ₁ Θ₂ M σ ∨
      (Quot.mk _ (b.1 + unitVec b.2), Quot.mk _ b.1) = erasureMiddleEdge n Θ₁ Θ₂ M σ) ∧
    SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b b'

end TiltedIsing

end
