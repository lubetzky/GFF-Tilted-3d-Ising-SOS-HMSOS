-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.SquareEntropyInfimum
public import TiltedIsing.External.Defs.MatchingRectangleEntropy

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped Topology
open TiltedIsing.Impl.Lozenge

/-- Specific entropy per fundamental cell: the infimum of positive square-block entropies.
The node below proves this is the square-block limit, as required in the proof of Lemma 5.3 [`lem:entropy-patch`]. -/
@[expose] noncomputable def matchingSpecificEntropy (μ : Measure PlaneHoneycombMatching) : ℝ :=
  squareEntropyInfimum (matchingRectangleEntropy μ)

end TiltedIsing.Impl.Dimers

end
