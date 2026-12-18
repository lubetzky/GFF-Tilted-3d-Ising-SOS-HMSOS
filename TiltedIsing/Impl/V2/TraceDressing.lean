-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement

public section

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- A single dressing constant for the stopped selection, fixed before the
temperature, slope and weight. The estimate uses the selection's own cold
scale, as required. -/
@[expose] def TraceDressingBoundV2_1
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    (S : P188.Selection F W support) : Prop :=
  ∃ M : P188.Pos, P188.Along S fun d T =>
    physicalChartParameterNorm T.parameter.val ≤ M.val * d

end TiltedIsing.V2
