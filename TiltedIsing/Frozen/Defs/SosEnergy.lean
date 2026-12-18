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
# `TiltedIsing.sosEnergy`

Source: the paper, remark after `def:sos`, §1 [`sec:intro`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The SOS energy `∑_{x ∈ T_n} ∑_{i=1,2} |h (x + eᵢ) - h x|` of a height function on the torus
`T_n = ⟦0, n-1⟧²` (remark after `def:sos`). -/
def sosEnergy (n : ℕ+) (h : ℤ × ℤ → ℤ) : ℤ :=
  ∑ x ∈ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ) ×ˢ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ),
    (|h (x.1 + 1, x.2) - h x| + |h (x.1, x.2 + 1) - h x|)

end TiltedIsing

end
