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
# `TiltedIsing.ConvergesLocally`

Source: the paper, Theorem 1(i) [`thm:gff-limits`], and §6 [`sec:transfer`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- Local convergence of laws of rooted height functions: for every finite window `A ⊂ ℤ²`
and every `η`, the probability that the height equals `η` on `A` converges. -/
def ConvergesLocally (P : ℕ+ → Measure (ℤ × ℤ → ℤ)) (μ : Measure (ℤ × ℤ → ℤ)) : Prop :=
  ∀ (A : Finset (ℤ × ℤ)) (η : ℤ × ℤ → ℤ),
    Tendsto (fun n ↦ P n {h | ∀ x ∈ A, h x = η x}) atTop (𝓝 (μ {h | ∀ x ∈ A, h x = η x}))

end TiltedIsing

end
