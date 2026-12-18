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
public import TiltedIsing.Frozen.Defs.GibbsLaw
public import TiltedIsing.Frozen.Defs.SosHeights
public import TiltedIsing.Frozen.Defs.SosEnergy

/-!
# `TiltedIsing.sosLaw`

Source: the paper, `def:sos`, §1 [`sec:intro`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The law of the rooted SOS height on the tilted torus. -/
noncomputable def sosLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : Measure (ℤ × ℤ → ℤ) :=
  gibbsLaw (sosHeights n Θ₁ Θ₂) (fun h ↦ (sosEnergy n h : ℝ)) id β

end TiltedIsing

end
