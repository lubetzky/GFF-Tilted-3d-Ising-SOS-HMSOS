-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterPrincipal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarAmplitude
public import TiltedIsing.Impl.RG.TorusFirstStepFixedRootOutput
import Mathlib.Tactic

/-! # The outer planar amplitude at the zero source is the allocated amplitude with no edges -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- The projection of the zero source is the zero source. -/
theorem torusFirstStepProjectSources_zero (T : RGTorusShape) (J : Finset FirstSourceEdge) :
    torusFirstStepProjectSources T J (0 : J → ℂ) = 0 := by
  funext edge
  simp [torusFirstStepProjectSources]

/-- At the zero source, the physical outer planar amplitude is the allocated amplitude of the
empty edge list, for the weights of the cutoff. -/
theorem physicalTorusOuterPlanarAmplitude_zero {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (cut : TorusFirstStepCutoff)
    (J : Finset FirstSourceEdge) (p : TorusFirstTreesPlanarInput) :
    physicalTorusOuterPlanarAmplitude D β ξ T cut (torusFirstStepProjectSources T J (0 : J → ℂ)) p =
      vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights p [] := by
  rw [torusFirstStepProjectSources_zero]
  rcases p with P | e
  · simp [physicalTorusOuterPlanarAmplitude, vacuumPlanarAllocatedAmplitude,
      physicalTorusOuterLiftedSourceFactor, rgPlanarPatternSourceMultiplier]
  · simp [physicalTorusOuterPlanarAmplitude, vacuumPlanarAllocatedAmplitude,
      physicalTorusOuterLiftedSourceFactor]

end TiltedIsing.Impl.RG.Packet3
