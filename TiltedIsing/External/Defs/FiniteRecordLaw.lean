-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory

/-- The distribution of a finite measurable record, as real atom masses. -/
@[expose] noncomputable def finiteRecordLaw {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (μ : Measure Ω) (X : Ω → α) (a : α) : ℝ := μ.real (X ⁻¹' {a})

end TiltedIsing.Impl.Dimers

end
