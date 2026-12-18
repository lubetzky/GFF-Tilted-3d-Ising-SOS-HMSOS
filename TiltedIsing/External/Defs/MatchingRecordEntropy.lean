-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Real
public import TiltedIsing.External.Defs.MatchingRecord
public import TiltedIsing.External.Defs.RecordEntropy

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- Entropy of the matching-edge data at the indicated vertices. -/
@[expose] noncomputable def matchingRecordEntropy (μ : Measure PlaneHoneycombMatching)
    (S : Finset HexVertex) : ℝ := recordEntropy μ (matchingRecord S)

end TiltedIsing.Impl.Dimers

end
