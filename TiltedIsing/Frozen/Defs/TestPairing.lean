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
# `TiltedIsing.testPairing`

Source: the paper, `eq:test-field`, §6 [`sec:transfer`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The pairing `⟨𝔥_k, f⟩ = ∑_{x ∈ ℤ²} (𝔥(x) - E 𝔥(x)) ∫_{x/k + [0,1/k)²} f(u) du` of the
centered rescaled height with a test function (`eq:test-field`). -/
noncomputable def testPairing (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℤ × ℤ → ℤ) : ℝ :=
  ∑' x : ℤ × ℤ, ((h x : ℝ) - ∫ g, (g x : ℝ) ∂μ) *
    ∫ u in {u : EuclideanSpace ℝ (Fin 2) |
        (x.1 : ℝ) / ((k : ℕ) : ℝ) ≤ u 0 ∧ u 0 < ((x.1 : ℝ) + 1) / ((k : ℕ) : ℝ) ∧
        (x.2 : ℝ) / ((k : ℕ) : ℝ) ≤ u 1 ∧ u 1 < ((x.2 : ℝ) + 1) / ((k : ℕ) : ℝ)}, f u

end TiltedIsing

end
