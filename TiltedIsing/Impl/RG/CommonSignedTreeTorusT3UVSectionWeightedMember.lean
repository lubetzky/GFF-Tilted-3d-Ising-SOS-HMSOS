-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedResolvent
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberScale
import Mathlib.Tactic

/-! # The weighted receiver resolvent on a selected member

The selected planar member scale caps reserve the combined inverse-row smallness for the
correction and the first native shell. Since the native-shell constant is nonnegative, those
caps imply the strict weighted smallness needed for the correction resolvent alone. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Weak51

/-- The selected member's inverse-row cap supplies the weighted reduced-kernel smallness, so its
plane resolvent has weighted `ℓ¹` mass at most two. The weight remains at the half-scale. -/
theorem uvSectionResolvent_weighted_l1_of_memberScaleCaps
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {κ s Cint Cgram : ℝ}
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s b ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hscale : P.s0.val = s) (hy : ‖P.y‖ ≤ s) (f : Fin 2) :
    Summable (fun z : Pt => jetKernelOneStepLineWeight κ (s / 2) z *
      ‖uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z‖) ∧
      ∑' z : Pt, jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z‖ ≤ 2 := by
  have hs : 0 ≤ s := by rw [← hscale]; exact P.s0.property.le
  have htail : 0 ≤ 4 * Ci' * s := by positivity
  have hsmall : 4 * (16 * Cint) * s ≤ 1 / 2 := by
    calc
      4 * (16 * Cint) * s ≤ 4 * (16 * Cint) * s + 4 * Ci' * s := le_add_of_nonneg_right htail
      _ = 4 * (16 * Cint + Ci') * s := by ring
      _ ≤ 1 / 2 := hCaps.inverseRows
  exact uvSectionResolvent_weighted_l1 P O Gc hscale hy hsmall f

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

