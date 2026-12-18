-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidAssembly
public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization

/-! # The signed item-4 reserve with the folded native sampler -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Item 4 in the native two-start units uses the native circular sampler
at every outgoing shell. The normalizations share this sampler and chart. -/
theorem chartTwoStartUnit_item4 (D : InfraredShellData) (c₁ cΓ M κ₀ ℓ : ℝ) :
    (chartTwoStartUnitCandidate D).Item4Conclusion c₁ cΓ M κ₀ ℓ :=
  (chartTwoStartUnitCandidate D).item4_of_valid (fun j => chartCellSampler_valid D (j + 1))
    c₁ cΓ M κ₀ ℓ

end TiltedIsing.Impl.Reference.GMT17Native
