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
public import TiltedIsing.Frozen.PhaseTree.WellDefined
public import TiltedIsing.Frozen.Defs.TiltedConfigs
public import TiltedIsing.Frozen.Defs.SameSpinComponent
public import TiltedIsing.Frozen.Defs.PhaseGraph

/-!
# `TiltedIsing.erasureMiddleEdge`

Source: the paper, Definition 2.16 [`def:ising-erasure`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The middle edge of the phase-tree path (`def:ising-erasure`): the two consecutive vertices
`(K-1)/2` and `(K+1)/2` of the unique path, of odd length `K`, from the occupied lower-end vertex to
the vacant upper-end vertex. When `K = 1` this is the path's single edge. The path is the unique
one given by the tree property of `phaseTree_wellDefined`. -/
noncomputable def erasureMiddleEdge (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : tiltedConfigs n Θ₁ Θ₂ M) :
    Quot (SameSpinComponent n Θ₁ Θ₂ σ.1) × Quot (SameSpinComponent n Θ₁ Θ₂ σ.1) :=
  let p := Classical.choose
    ((phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1.existsUnique_path
      (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
      (Quot.mk _ (0, 0, (M : ℤ) + 1)))
  (p.getVert ((p.length - 1) / 2), p.getVert ((p.length + 1) / 2))

end TiltedIsing

end
