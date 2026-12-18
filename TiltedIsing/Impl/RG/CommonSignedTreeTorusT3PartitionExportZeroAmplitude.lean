-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalAmplitude
import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceSpatial

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer

/-- The ordinary prepared input on a fixed frame is independent of the
source support at zero amplitude. This identifies the input to all
regular and terminal zero-amplitude vacuum orders. -/
theorem physicalTorusCompensatedUVPolynomial_zero_eq_empty
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (frame : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (E : Finset CoefficientRgEdge) :
    physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites E 0 =
      physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites
        (∅ : Finset CoefficientRgEdge) 0 := by
  simp only [physicalTorusCompensatedUVPolynomial, torusFirstStepProjectSources_zero,
    lastModeSampledSourceSpatialInput_zero]

end TiltedIsing.Impl.RG.Packet3

end
