-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedImages
import Mathlib.Tactic

/-! # The deterministic primitive order of planar UV field windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical

private theorem uvPlanarTaggedColor_zero_congr
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r+1)) {U V : ℕ → Raw}
    (h : U 0 = V 0) :
    physicalT3NativeUVPlanarTaggedColor g d U 0 =
      physicalT3NativeUVPlanarTaggedColor g d V 0 := by
  funext n a x
  unfold physicalT3NativeUVPlanarTaggedColor
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz (j : Fin (r+1)) : (z j).val = 0 := by
    have hlt := (z j).isLt
    omega
  simp only [hz, h]

/-- Order zero of the tagged planar expansion uses only the deterministic
compensator. All its carry and contraction addresses use the same child. -/
theorem physicalT3_uvPlanarTaggedRoot_zero_congr
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {U V : ℕ → Raw} (h : U 0 = V 0) (j : OrderedFieldRoot) :
    physicalT3NativeUVPlanarTaggedRoot g U 0 j =
      physicalT3NativeUVPlanarTaggedRoot g V 0 j := by
  rcases j with j | (j | ⟨r, j⟩)
  · exact h
  · exact uvPlanarTaggedColor_zero_congr g j.datum h
  · simp only [physicalT3NativeUVPlanarTaggedRoot, uvPlanarTaggedColor_zero_congr g j h]

end TiltedIsing.Impl.RG.Packet3
