-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.V2.CoefficientRgCore
public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersOn
import all TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersOn
public import TiltedIsing.Impl.V2.CoefficientRgCoreSpine7StoppedTrajectory

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Lozenge
open TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.V2

/-- Merge the K-scoped stopped law with the producers
on the common cold range, using the independently supplied diagonal mass. -/
theorem coefficientRgCoreV2_of_tracedWorkerProducers_forP8On_and_selectedDiagonalMass
    (hP : HoneycombTorusParitySignInput)
    (hL : FreeLiquidLawExistenceInput)
    (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : GMT17Proposition10Input)
    (hP5Inputs : ∀ (F : Family) (hF : Admissible F), Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hCharacter : ∀ D : AdaptedInfraredCutoffData, Packet8UVYNativeCharacterReadout D)
    (hNative : ∀ (F : Family) (hF : Admissible F), Packet8NativeInputsForP8On (hP5Inputs F hF))
    (hP9 : ∀ (F : Family) (hF : Admissible F), ∃ β₉ : ℝ,
      Packet10AnnularEdgeSourceCumulantProducer
        (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
          (hP5Inputs F hF).toPacket10SectorLawStoppedProducerInputsOn β₉))
    (hMass : ∀ (F : Family), Admissible F → SelectedDiagonalMass F) :
    CoefficientRgCoreV2 :=
  coefficientRgCoreV2_of_tracedWorkerProducers_stoppedTrajectoryOn_and_selectedDiagonalMass
    hP hL hBrouwer hPrinted
    (fun F hF => (hP5Inputs F hF).toPacket10SectorLawStoppedProducerInputsOn)
    hCharacter (fun F hF => packet8_traced_inputs_of_stoppedForP8On (hP5Inputs F hF) (hNative F hF))
    hP9 hMass

end TiltedIsing.Impl.RG.Weak51

end
