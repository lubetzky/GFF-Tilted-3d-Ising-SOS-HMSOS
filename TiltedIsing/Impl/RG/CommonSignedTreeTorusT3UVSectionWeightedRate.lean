-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedMember
import Mathlib.Tactic

/-! # Restricting the member resolvent to a slower spatial rate

The selected-member caps give the resolvent mass at rate `κ √(s/2)`. This adapter transfers that
bound to the rate `a √sc` used by the weighted pinned-leg input, provided the explicit rate
comparison holds.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Weak51

/-- A smaller stretched-exponential rate preserves the member resolvent mass bound. -/
theorem uvSectionResolvent_weighted_l1_of_memberScaleCaps_atRate
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {κ s Cint Cgram : ℝ}
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s b ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hscale : P.s0.val = s) (hy : ‖P.y‖ ≤ s)
    {a sc : ℝ} (ha : 0 ≤ a) (hsc : 0 ≤ sc)
    (hrate : a * Real.sqrt sc ≤ κ * Real.sqrt (s / 2)) (f : Fin 2) :
    Summable (fun z : Pt => jetKernelOneStepLineWeight a sc z *
      ‖uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z‖) ∧
      ∑' z : Pt, jetKernelOneStepLineWeight a sc z *
        ‖uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z‖ ≤ 2 := by
  obtain ⟨hbig, hmass⟩ := uvSectionResolvent_weighted_l1_of_memberScaleCaps
    P O Gc hCaps hCi' hscale hy f
  have hs : 0 ≤ s := by rw [← hscale]; exact P.s0.property.le
  have hs2 : 0 ≤ s / 2 := div_nonneg hs (by norm_num)
  have hpoint (z : Pt) : jetKernelOneStepLineWeight a sc z ≤
      jetKernelOneStepLineWeight κ (s / 2) z := by
    unfold jetKernelOneStepLineWeight
    apply Real.exp_le_exp.mpr
    rw [Real.sqrt_mul hsc, Real.sqrt_mul hs2]
    have hroot : 0 ≤ Real.sqrt ‖rgIntegerDisplacement z‖ := Real.sqrt_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hrate hroot
    calc
      a * (Real.sqrt sc * Real.sqrt ‖rgIntegerDisplacement z‖) ≤
          (κ * Real.sqrt (s / 2)) * Real.sqrt ‖rgIntegerDisplacement z‖ :=
        calc
          _ = (a * Real.sqrt sc) * Real.sqrt ‖rgIntegerDisplacement z‖ := by
            rw [← mul_assoc]
          _ ≤ (κ * Real.sqrt (s / 2)) * Real.sqrt ‖rgIntegerDisplacement z‖ := hmul
      _ = κ * (Real.sqrt (s / 2) * Real.sqrt ‖rgIntegerDisplacement z‖) := by ring
  have hle (z : Pt) : jetKernelOneStepLineWeight a sc z *
      ‖uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z‖ ≤
      jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z‖ :=
    mul_le_mul_of_nonneg_right (hpoint z) (norm_nonneg _)
  have hsum : Summable (fun z : Pt => jetKernelOneStepLineWeight a sc z *
      ‖uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z‖) :=
    hbig.of_nonneg_of_le
      (fun z => mul_nonneg (jetKernelOneStepLineWeight_nonneg a sc z) (norm_nonneg _)) hle
  exact ⟨hsum, (hsum.tsum_le_tsum hle hbig).trans hmass⟩

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
