-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

@[expose] public section

namespace TiltedIsing.Impl.Transfer

/-- External input.
The Birkhoff average convention is Mathlib's `birkhoffAverage`. -/
def BoundedBirkhoffInput : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (S : Ω → Ω) (h : Ω → ℝ),
    MeasureTheory.MeasurePreserving S μ μ → Measurable h →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂μ, |h ω| ≤ C) →
    ∀ᵐ ω ∂μ, ∃ ℓ : ℝ,
      Filter.Tendsto (fun n : ℕ => birkhoffAverage ℝ S h n ω) Filter.atTop (nhds ℓ)

end TiltedIsing.Impl.Transfer
