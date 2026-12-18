-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagLinearPairing
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredOrdinaryFlow
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.RouteBMatchedCovariance
import TiltedIsing.Impl.RG.RouteBOldUnitBounds
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers Packet3 TiltedIsing.Impl.Reference Packet7R1

/-- The change of the linear multiplier is priced by its actual native
ratio. At shell zero it uses the reference UV ratio, while both
prescribed histories have zero incoming ratio. -/
theorem packet8NativeRunYLinearPairing_relativePairing_of_ratio
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) (j : ℕ)
    {a κ c₁ cΓ M : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hShell : ∀ z : ℂ, ‖z‖ ≤ a → SourceRGShellBounds T.native j κ c₁ cΓ
      (criticalComplexShells T.native (fun _ => z) true j))
    (hu : ‖nativeStepRatio T.native g j‖ ≤ a / 4)
    (hv : ‖(T.normalization.z j : ℂ)‖ ≤ a / 4) :
    let D := movingNativeChart T.outer
    let X := routeBRestoreInitialOrdinaryQuartic D g (routeBOrientedTaylorRun D b g c V hfin)
    let Y := packet8NativeRunYLinearPairing T
    X.RelativePairing Y j κ c₁ cΓ M
      ((16 / a + 4) * ‖nativeStepRatio T.native g j - (T.normalization.z j : ℂ)‖) := by
  intro D X Y
  let u := nativeStepRatio T.native g j
  let v := (T.normalization.z j : ℂ)
  have hXR : (X.history j).2 = if j = 0 then 0 else u := by
    cases j <;> rfl
  have hYR : (Y.history j).2 = v := T.nativeState_ratio_eq hT j
  have hu' : ‖(X.history j).2‖ ≤ 1 / 2 := by
    rw [hXR]
    split
    · norm_num
    · exact hu.trans (by linarith)
  have hv' : ‖(Y.history j).2‖ ≤ 1 / 2 := hYR ▸ hv.trans (by linarith)
  have hGuard : 1 + routeBReferenceIncoming T.native g j ≠ 0 := by
    change 1 + (X.history j).2 ≠ 0
    intro hz
    have hz' : (X.history j).2 = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
    rw [hz', norm_neg, norm_one] at hu'
    norm_num at hu'
  let P z := sourceRGShellPairing T.native
    (criticalComplexShells T.native (fun _ => z) true j)
  have hXP : X.toPrimitive.paired j = P u := by
    change (routeBOrientedTaylorRun D b g c V hfin).toPrimitive.paired j = _
    rw [(routeBOrientedTaylorRun_paired_eq_nativeShell D b g c V hfin j hGuard).1]
    apply congrArg (sourceRGShellPairing T.native)
    funext flavor q
    rw [show physicalNativeShellChart D = T.native from rfl]
    simp only [u, criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true]
  have hYP : Y.toPrimitive.paired j = P v := by
    rw [packet8NativeRunYLinearPairing_prepared T hT j]
    apply congrArg (sourceRGShellPairing T.native)
    funext flavor q
    simp only [v, criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true]
  obtain ⟨hLine, hEntry⟩ := packet8RouteB_referenceRatioDifference_of_shellBounds
    T.native j ha ha₁ hShell hu hv
  have hCtrl : Nonempty (JetKernelTreeShellControl (X.toPrimitive.paired j) κ
      (infraredScale T.native.shell j) c₁ cΓ) := by
    rw [hXP]
    exact (hShell u (hu.trans (by linarith))).1.2
  obtain ⟨ctrl⟩ := hCtrl
  have hOld : ‖(X.history j).2 - (Y.history j).2‖ ≤ ‖u - v‖ := by
    rw [hXR, hYR]
    split
    · rename_i hj
      have hv₀ : v = 0 := by simp [v, hj, T.normalization.z_zero]
      simpa only [hv₀, sub_zero, norm_zero] using (norm_nonneg u)
    · exact le_rfl
  let price := (8 / a) * ‖u - v‖ + 2 * (‖u - v‖ - ‖(X.history j).2 - (Y.history j).2‖)
  have hPrice : (8 / a) * ‖u - v‖ ≤ price :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr hOld))
  have h₁ : 0 ≤ c₁ := ctrl.line_pos.le
  have hΓ : 0 ≤ cΓ := ctrl.gram_pos.le
  have hs : 0 < infraredScale T.native.shell j := ctrl.scale_pos
  have hRelative := packet8RouteB_relativePairing_of_preparedDifference X Y rfl j
    (M := M) (d := price) hu' hv' ctrl (by
      intro scale l m
      rw [hXP, hYP]
      refine ⟨(hLine l m).1, (hLine l m).2.trans ?_⟩
      rw [norm_sub_rev v u]
      calc
        _ = (((8 / a) * ‖u - v‖) * c₁ / infraredScale T.native.shell j) *
            infraredScale T.native.shell j ^ (l.2.order + m.2.order) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice h₁) hs.le)
          (pow_nonneg hs.le _)) (by
      intro scale l m
      rw [hXP, hYP]
      refine (hEntry l m).trans ?_
      rw [norm_sub_rev v u]
      calc
        _ = (((8 / a) * ‖u - v‖) * cΓ * infraredScale T.native.shell j) *
            infraredScale T.native.shell j ^ (l.1.2.order + m.1.2.order) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice hΓ) hs.le)
          (pow_nonneg hs.le _))
  convert hRelative using 1
  dsimp only [price]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
