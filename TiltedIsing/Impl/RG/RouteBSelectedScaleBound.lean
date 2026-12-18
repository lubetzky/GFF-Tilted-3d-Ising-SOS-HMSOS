-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactSamplingGeometry

/-! # Scale bound for the selected reference chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Weak51

/-- The selected chart's sampling radius bounds its initial scale. -/
theorem routeB_selectedScale_half_le_one
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (hW : Nonempty W.weights) :
    s.val / 2 ≤ 1 := by
  obtain ⟨w⟩ := hW
  let y : DressedSourceParameter s.val b := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg P.hb.le s.property.le⟩
  let i : W.weights × DressedSourceParameter s.val b := (w, y)
  have h := (routeB_selectedChart_samplingGeometry_zero P i).1
  have hv := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff
    (packet7C3SelectedChart P i) 0).2
  linarith [Real.pi_lt_four]

end TiltedIsing.Impl.RG.Packet3
