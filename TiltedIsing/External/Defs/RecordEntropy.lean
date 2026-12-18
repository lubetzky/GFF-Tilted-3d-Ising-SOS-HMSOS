-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Real
public import TiltedIsing.External.Defs.FiniteRecordLaw
public import TiltedIsing.External.Defs.ShannonEntropy

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory

/-- Natural-log Shannon entropy of a finite record. -/
@[expose] noncomputable def recordEntropy {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (μ : Measure Ω) (X : Ω → α) : ℝ := shannonEntropy (finiteRecordLaw μ X)

end TiltedIsing.Impl.Dimers

end
