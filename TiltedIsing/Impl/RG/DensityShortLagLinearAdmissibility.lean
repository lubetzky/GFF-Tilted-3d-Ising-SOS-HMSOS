-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagLinearPairing
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourcePairedShellControl
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroBudget
import TiltedIsing.Impl.RG.CoefficientRgSourceFlowGrowth
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers Packet3 TiltedIsing.Impl.Reference Packet7R1

/-- Replacing the physical pairing by its linear part preserves the erased
Item 5 data. The prepared linear bounds have a factor two in reserve for
the inverse incoming divisor. -/
theorem packet8NativeRunYLinearPairing_admissible_of_shellBounds
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κ b ρ Cend Cz Cs c₁ cΓ M δ : ℝ} {J : ℕ}
    (hPhys : (packet8NativeRunYPhysical T).withoutSources.Admissible
      κ b ρ Cend Cz Cs (2 * c₁) (2 * cΓ) M δ 0 J)
    (hShell : ∀ j ≤ J, SourceRGShellBounds T.native j κ c₁ cΓ
      (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j)) :
    (packet8NativeRunYLinearPairing T).withoutSources.Admissible
      κ b ρ Cend Cz Cs (2 * c₁) (2 * cΓ) M δ 0 J := by
  obtain ⟨h₀, hOrd, hLaw, hSym, hTrans, hEnd, hPhysical⟩ := hPhys
  refine ⟨h₀, hOrd, hLaw, hSym, hTrans, hEnd, ?_⟩
  intro j hj
  obtain ⟨hJet, hIn, hOut, hSource, _⟩ := hPhysical j hj
  refine ⟨hJet, hIn, hOut, hSource, ?_⟩
  let D := physicalKernelChart (movingNativeChart T.outer) false
  let G := sourceRGShellPairing T.native
    (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j)
  let z := ((packet8NativeRunYPhysical T).history j).2
  have hG : D.item5ShellControl j G κ c₁ cΓ M := by
    change Nonempty (JetKernelTreeShellControl G κ (infraredScale T.native.shell j) c₁ cΓ)
    exact (hShell j hj).1.2
  have hz : ‖z‖ ≤ 1 / 2 := by
    obtain ⟨_, _, hRatios⟩ := hT.ratios
    change ‖KernelChart.z (PhysicalT2BulkHistory.state (movingNativeChart T.outer)
      T.compensated j).1‖ ≤ 1 / 2
    rw [T.nativeState_ratio_eq hT j]
    have h := (hRatios j).2.2.1
    rw [(hRatios j).1] at h
    exact h.le.trans (by norm_num)
  have hi : ‖(1 + z)⁻¹‖ ≤ 2 := (norm_inv_one_add_le z hz).trans (by linarith only [hz])
  change D.item5ShellControl j (rescalePairing G (1 + z)⁻¹) κ (2 * c₁) (2 * cΓ) M
  exact D.item5ShellControl_rescale_of_norm_le j hG _ (by norm_num) hi

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
