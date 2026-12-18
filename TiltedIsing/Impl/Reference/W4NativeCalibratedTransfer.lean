-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeLagRows
import TiltedIsing.Impl.Reference.NativeInsertion

/-! # Native transfer in the calibrated units of the W4 marked insertion -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The signed native transfer advances the calibrated insertion with the
same incoming UV calibration. In W4 at depth zero this identifies the left
side of the required mask equality with the depth-one native potential. -/
theorem nativeReceivingTransfer_calibratedInsertion
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) :
    nativeReceivingTransfer G g L j (nativeCalibratedInsertion G g w L j) =
      nativeCalibratedInsertion G g w L (j + 1) := by
  simp only [nativeReceivingTransfer, nativeCalibratedInsertion, map_smul,
    nativeSourcePotential_succ_eq_transfer]

end TiltedIsing.Impl.Reference.Packet7R1
