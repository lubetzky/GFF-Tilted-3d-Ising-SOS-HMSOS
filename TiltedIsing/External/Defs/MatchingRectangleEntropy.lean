-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Real
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.MatchingRecordEntropy
public import TiltedIsing.External.Defs.EntropyRectangle

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory

/-- Shannon entropy of the actual black-vertex data in the rectangle. -/
@[expose] noncomputable def matchingRectangleEntropy (μ : Measure PlaneHoneycombMatching)
    (a b : ℕ) : ℝ := matchingRecordEntropy μ (entropyRectangle a b)

end TiltedIsing.Impl.Dimers

end
