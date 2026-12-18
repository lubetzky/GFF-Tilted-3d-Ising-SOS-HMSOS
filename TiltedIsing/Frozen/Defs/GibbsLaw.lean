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
# `TiltedIsing.gibbsLaw`

Source: the paper, Definition 1.1 [`def:3dIsing`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The law of the observable `obs` under the Gibbs measure on the configuration set `S` with
energy `E` at inverse temperature `β`: the configuration `a ∈ S` has probability
`exp (-β E a) / Z` with `Z = ∑_{a ∈ S} exp (-β E a)`. -/
noncomputable def gibbsLaw {α γ : Type*} [MeasurableSpace γ] (S : Set α) (E : α → ℝ)
    (obs : α → γ) (β : ℝ) : Measure γ :=
  (∑' a : S, ENNReal.ofReal (Real.exp (-β * E a)))⁻¹ •
    Measure.sum (fun a : S ↦ ENNReal.ofReal (Real.exp (-β * E a)) • Measure.dirac (obs a))

end TiltedIsing

end
