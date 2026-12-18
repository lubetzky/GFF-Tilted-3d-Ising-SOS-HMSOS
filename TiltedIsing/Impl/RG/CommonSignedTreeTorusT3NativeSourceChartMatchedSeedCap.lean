-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedOrdinaryMass

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Weak51
open scoped ENNReal

/-- The corrected seed of the supplied trajectory has a degree-weighted
bound from its marked endpoint, counterterm and outer correction. -/
theorem compensated_normAt_le_of_markedZero_of_outerControl
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (κ : {u : ℝ // 0 < u})
    {η ρ Y c₁ cΓ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hDegree : ρ ≤ T.degree.val⁻¹)
    (hd : 0 ≤ d) (hY : 0 ≤ Y) (hScale : T.scale.val ≤ 1)
    (hSpace : 2 * κ.val * Real.sqrt T.scale.val + η ≤ T.spatialWeight.val)
    (hy : ‖T.parameter.val‖ ≤ Y * d)
    (G : JetKernelTreeShellControl (sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer))
      κ.val (infraredScale T.outer.shell 0) c₁ cΓ)
    (hReserve : (2 : ℝ) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) :
    let B := 16 * (1 + 4 / η^2 + 24 / η^4) * (T.scale.val^2)⁻¹ + (6 * ρ^2 + ρ^4) * Y
    (c₁ / cΓ) * (B * d) ≤ 1 →
    T.compensated.normAt κ.val ρ (infraredScale T.native.shell 0) ≤
      ENNReal.ofReal ((6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2) * (B * d)) := by
  intro B hSmall
  have hs := T.scale.property
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hOuter := T.outerInput_norm_le_of_markedZero κ hη hρ.le hDegree hd hScale hSpace hy
  have hNorm := physicalNativeUVBulkKernel_normAt_le_of_outerNorm T.outer T.outerInput G hρ hReserve
    (mul_nonneg hB hd) hOuter hSmall
  have hScaleEq : infraredScale (movingNativeChart T.outer).shell 0 =
      infraredScale T.native.shell 0 := rfl
  rw [hScaleEq] at hNorm
  exact hNorm

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

