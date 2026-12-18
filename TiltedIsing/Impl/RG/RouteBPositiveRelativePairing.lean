-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedRestore
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.RouteBPhysicalCovariance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRatio

/-! # The relative pairing on the positive Route B shells -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The restored reference and physical expansions use their own incoming
ratios on each positive shell. The normalized curvature and the change in
the incoming ratio bound their old-unit pairing difference. -/
theorem packet8RouteB_relativePairing_positive_of_curvature_and_ratio
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin)
    (j : ℕ) (hj : 0 < j) {a κ C Γ μ : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hμ : 0 < μ) :
    let A := movingNativeChart T.outer
    let D := T.native
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)
    let Y := packet8NativeRunYPhysical T
    (∀ z : ℂ, ‖z‖ ≤ a → SourceRGShellBounds D j κ C Γ
      (criticalComplexShells D (fun _ => z) true j)) →
    ‖(X.history j).2‖ ≤ a / 4 → ‖(Y.history j).2‖ ≤ a / 4 →
    SourceRGShellBounds D j κ C Γ (fun w q => (μ : ℂ)⁻¹ *
      (T.shells j w q - criticalComplexShells D (fun _ => (Y.history j).2) true j w q)) →
    X.RelativePairing Y j κ C Γ 1
      (2 * (μ + (8 / a) * ‖(Y.history j).2 - (X.history j).2‖) +
        4 * ‖(X.history j).2 - (Y.history j).2‖) := by
  intro A D X Y hS hX hY hCurv
  have hXR : (X.history j).2 = nativeStepRatio D g j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rfl
  have hYR (k : ℕ) : (Y.history k).2 = (T.normalization.z k : ℂ) :=
    T.nativeState_ratio_eq hT k
  have hShell := T.shells_eq_criticalComplexShells (fun k => (Y.history k).2) j (hYR j)
    (fun k _ _ => hYR k)
  have hDiv : 1 + routeBReferenceIncoming D g j ≠ 0 := by
    change 1 + (X.history j).2 ≠ 0
    intro h
    have hNeg : (X.history j).2 = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
    rw [hNeg, norm_neg, norm_one] at hX
    linarith only [hX, ha₁]
  have hLinear (w : Fin 2) (q : ℝ × ℝ) :
      criticalComplexShells D (nativeStepRatio D g) true j w q =
        criticalComplexShells D (fun _ => (X.history j).2) true j w q := by
    simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true, hXR]
  apply packet8RouteB_relativePairing_of_causalShells D (physicalKernelChart A false)
    rfl rfl rfl X Y j ha ha₁ hμ hS hX hY
  · have hPair := (routeBOrientedTaylorRun_paired_eq_nativeShell A b g c V hfin j hDiv).1
    change (routeBOrientedTaylorRun A b g c V hfin).toPrimitive.paired j = _
    rw [hPair]
    exact congrArg (sourceRGShellPairing D) (funext fun w => funext (hLinear w))
  · have hPair := (p8YPhysical_state_of_isMatched T hT j).2
    exact hPair.trans (congrArg (sourceRGShellPairing D) hShell)
  · rw [hShell] at hCurv
    exact hCurv

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
