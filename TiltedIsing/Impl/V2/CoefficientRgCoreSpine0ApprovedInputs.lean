-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.V2.CoefficientRgCore
public import TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagKeptGlue
import all TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagKeptGlue
import TiltedIsing.Impl.KSW.KSWTheorem1Proof
public import TiltedIsing.Impl.V2.CoefficientRgCoreSpine1ApprovedInputs

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers FiniteWindow.TwoRun PlaneContract Packet3
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.V2

/-- The coefficient RG theorem from the two remaining inputs. -/
theorem coefficientRgCoreV2_of_approvedInputs
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    CoefficientRgCoreV2 := by
  refine coefficientRgCoreV2_of_shortLag_endToEnd_of_approvedInputs hksw hPrinted ?_
  intro F hF
  apply shortLagCompactF54At_on_of_approvedInputs hksw hPrinted F hF
  exact (min_le_right ..).trans (min_le_left ..)

end TiltedIsing.Impl.RG.Weak51

namespace TiltedIsing.V2

/-- The core follows from the two external inputs. -/
theorem coefficientRgCoreV2_of_GMT17Proposition10Input
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
    CoefficientRgCoreV2 :=
  TiltedIsing.Impl.RG.Weak51.coefficientRgCoreV2_of_approvedInputs
    TiltedIsing.KSWDraft.theorem1 hPrinted

end TiltedIsing.V2

end
