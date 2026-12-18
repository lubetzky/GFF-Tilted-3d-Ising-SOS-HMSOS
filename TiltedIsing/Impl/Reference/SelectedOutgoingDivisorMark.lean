-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneOutgoingDivisorMark
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.SelectedShortLagRatioShift
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import Mathlib.Tactic

/-! # Half-rate for the outgoing field part of an ordinary shell change -/

public section

open Metric
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- With the other data of a shell held fixed, the adjacent native
outgoing divisors charge the half-rate to the unnormalized row mass. -/
theorem selectedPositionPlaneOrdinaryDivisorInjection_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ i j (g : ℂ), g ∈ ball (0 : ℂ) d →
        let D := packet7C3SelectedChart P i
        ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 → ‖nativeStepRatio D g (j+2)‖ ≤ 1/201 →
        ∀ {I J : Fin 2 → Type*} (labels : NativePositionWordLabels I)
          (contacts : NativePositionWordLabels J) (G : NativePositionShellGeometry)
          (T : NativePositionTrimGeometry) (incoming : ℂ)
          (U : NativePositionWords labels) (a : NativePositionWords contacts)
          (κ ρ R : ℝ), 0 ≤ ρ → 0 < R →
        let L := nativePositionShellWordLabels labels contacts
        let row k := nativePositionShellCoefficients labels contacts G T incoming (nativeDivisor D g k) U a
        let raw := nativePositionShellCoefficients labels contacts G T incoming 1 U 0
        let mass (width : ℝ) := nativeJetPlaneFamilyMass (L.degree 0) κ width R R (L.directions 0)
        mass ((24/25)*ρ) (row (j+2) 0 - row (j+1) 0) ≤
          ENNReal.ofReal (C * ‖g‖ * decay (1/2)^(j+1)) * mass ρ (raw 0) := by
  obtain ⟨S, hS, hShift⟩ := selectedNativeShortLagRatioShift_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d, C, hd, hC, h⟩ := hShift P hs
  refine ⟨d, 51*C, hd, by positivity, ?_⟩
  intro i j g hg D hy hx I J labels contacts G T incoming U a κ ρ R hρ hR L row raw mass
  have hDelta : ‖nativeDivisor D g (j+2) - nativeDivisor D g (j+1)‖ ≤
      C * ‖g‖ * decay (1/2)^(j+1) := by
    rw [nativeDivisor_eq_one_add_stepRatio, nativeDivisor_eq_one_add_stepRatio, add_sub_add_left_eq_sub]
    exact (h i (j+1) g hg).1
  refine (nativePositionShellCoefficients_ordinary_outgoingDivisor_differenceMass_le
    labels contacts G T incoming (nativeDivisor D g (j+2)) (nativeDivisor D g (j+1)) U a
    κ ρ R hρ hR
    (nativeDivisor_ne_zero_of_stepRatio_le D g _ (hx.trans (by norm_num)))
    (nativeDivisor_ne_zero_of_stepRatio_le D g _ (hy.trans (by norm_num)))
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g _ hx)
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g _ hy)).trans ?_
  apply mul_le_mul' ?_ le_rfl
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 51 * (C * ‖g‖ * decay (1/2)^(j+1)) := mul_le_mul_of_nonneg_left hDelta (by norm_num)
    _ = _ := by ring

end TiltedIsing.Impl.Reference.Packet7R1
