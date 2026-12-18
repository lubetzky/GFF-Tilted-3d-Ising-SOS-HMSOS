-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYNativeCharacter
public import TiltedIsing.Impl.Reference.C3WardFreeCalibration

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

/-- The native character readout follows from the Step 1 bare
cumulant theorem and the unconditional zero-coupling Ward calibration. -/
theorem packet8UVYNativeCharacterReadout_of_step1 :
    ∀ D, Packet8UVYNativeCharacterReadout D := by
  exact packet8UVYNativeCharacterReadout_of_step1_and_freeCalibration
    (fun D ω => TiltedIsing.Impl.Reference.packet7C3WardInitialDensity_zero D ω)

example : ∀ D, Packet8UVYNativeCharacterReadout D :=
  packet8UVYNativeCharacterReadout_of_step1

end TiltedIsing.Impl.RG.Weak51

end
