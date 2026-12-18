-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.V2.CoefficientRgCore
public import TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagReferenceCalibration
import all TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagReferenceCalibration
public import TiltedIsing.Impl.V2.CoefficientRgCoreSpine3SelectedContacts

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter MeasureTheory Set Packet3 FiniteWindow.TwoRun PlaneContract
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Transfer
open scoped ENNReal
open TiltedIsing.V2

/-- The canonical ShortLag probe with the selected contacts and reference
calibration supplied by the inputs. -/
theorem coefficientRgCoreV2_of_shortLag_endToEnd_of_calibratedReference
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    (fun {H3 Calibration : Prop} (_ : H3 → Calibration → CoefficientRgCoreV2) =>
      H3 → CoefficientRgCoreV2)
      (coefficientRgCoreV2_of_shortLag_endToEnd_of_selectedContacts hksw hPrinted) := by
  intro hRouteBH3
  refine coefficientRgCoreV2_of_shortLag_endToEnd_of_selectedContacts hksw hPrinted hRouteBH3 ?_
  intro F hF _
  exact shortLagProbe_referenceCalibration_of_approvedInputs
    weightedBulkLocalStatisticsInput_holds freeLiquidLawExistenceInput_holds hksw hPrinted F hF _

end TiltedIsing.Impl.RG.Weak51

end
