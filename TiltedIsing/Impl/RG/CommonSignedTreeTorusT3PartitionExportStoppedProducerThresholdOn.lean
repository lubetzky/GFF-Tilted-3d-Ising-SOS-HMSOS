-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawFromScopedProducersOn

public section

namespace TiltedIsing.Impl.RG.Weak51

/-- Impose the common cold threshold for the stopped comparison while
retaining the pressure chart and its sector-source estimates. -/
@[expose] def Packet10SectorLawChartInputsOn.raiseThreshold
    {F : Family} (C : Packet10SectorLawChartInputsOn F) (cold : ℝ) :
    Packet10SectorLawChartInputsOn F where
  weights := C.weights
  shape := C.shape
  shape_le := C.shape_le
  scopedLaw := C.scopedLaw
  threshold := max C.threshold cold
  threshold_pos := C.threshold_pos.trans_le (le_max_left ..)
  pressureChart β hβ := C.pressureChart β ((le_max_left ..).trans hβ)
  sectorSource β hβ := C.sectorSource β ((le_max_left ..).trans hβ)

end TiltedIsing.Impl.RG.Weak51
