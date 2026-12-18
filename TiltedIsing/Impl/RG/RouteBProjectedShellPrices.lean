-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAtomicMarkedBudget
public import TiltedIsing.Impl.RG.SelectedCausalFlowCaps
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourcePairedShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
import TiltedIsing.Impl.Reference.W4OrdinarySeedCap

/-! # Old-unit shell prices of the projected physical expansion -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference.Packet7R1

/-- At a receiving rate bounded by the causal rate, the projected physical
run has old-unit line and Gram prices at most twice the causal prices.
The same bound applies after any source rescaling. -/
theorem packet8RouteBProjected_shellPrices_of_causalCaps
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    (C : JetFlowConstants) {B M K cPlanar Cp : ℝ}
    (hCaps : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hκC : κ ≤ C.κ)
    (h₁ : 2 * C.c₁ ≤ c₁) (hΓ : 2 * C.cΓ ≤ cΓ) (ell : ℝ) (j : ℕ) :
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
    D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ 1 := by
  intro D Y
  let Y₀ := packet8NativeRunYPhysical T
  let ζ := 1 + (Y₀.history j).2
  have hRatio : (Y₀.history j).2 = (T.normalization.z j : ℂ) := T.nativeState_ratio_eq hT j
  have hSmall : ‖(Y₀.history j).2‖ ≤ 1 / 192 := by
    rw [hRatio, Complex.norm_real, Real.norm_eq_abs]
    exact hCaps.2.2.1 j
  have hζ : ζ ≠ 0 := packet8NativeRunYPhysical_nonzeroIncomingDivisors_of_isMatched T hT j
  have hLow : (1 / 2 : ℝ) ≤ ‖ζ‖ := by
    have ht := norm_sub_le ζ (Y₀.history j).2
    rw [show ζ - (Y₀.history j).2 = 1 by dsimp [ζ]; ring, norm_one] at ht
    linarith only [ht, hSmall]
  have hInv : ‖ζ⁻¹‖ ≤ 2 := by
    rw [norm_inv, ← one_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hζ)).mpr (by linarith only [hLow])
  have hNew := sourceRGShellBounds_kappa_mono ((hCaps.2.2.2.1 j).2.2) hκ hκC
  have hPair : Y₀.toPrimitive.paired j = sourceRGShellPairing T.native (T.shells j) :=
    (p8YPhysical_state_of_isMatched T hT j).2
  obtain ⟨G⟩ := hNew.1.2
  have hG : Nonempty (JetKernelTreeShellControl (Y₀.toPrimitive.paired j) κ
      (infraredScale D.shell j) C.c₁ C.cΓ) := by
    rw [hPair]
    exact ⟨G⟩
  obtain ⟨G'⟩ := hG
  have hOld : rescalePairing (Y₀.toPrimitive.paired j) ζ⁻¹ = Y.oldPair j :=
    item4_rescalePairing_cancel (Y₀.oldPair j) ζ hζ
  have hControl := (rescalePairing_shellControl G' ζ⁻¹ 2 (by norm_num) hInv).monoConst h₁ hΓ
  rw [hOld] at hControl
  simpa only [D, KernelChart.item5ShellControl, physicalKernelChart] using
    (show Nonempty (JetKernelTreeShellControl (Y.oldPair j) κ
      (infraredScale D.shell j) c₁ cΓ) from ⟨hControl⟩)

end TiltedIsing.Impl.RG.Weak51
