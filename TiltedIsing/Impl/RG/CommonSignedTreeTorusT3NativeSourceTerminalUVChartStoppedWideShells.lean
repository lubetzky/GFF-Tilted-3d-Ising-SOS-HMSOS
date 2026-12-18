-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps
import all TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Transfer Weak51

/-- The wide line and Gram controls for the planar comparison and the
ordinary Wick estimate use the same matched normalization. The spatial
rate ceiling and smallness threshold precede the selected trajectory. -/
theorem runningSource_wideShellInputs_of_matched
    (support : ℝ) (hsupport : 0 < support) :
    ∃ cap ε K c₁ cΓ Cp : ℝ,
      0 < cap ∧ 0 < ε ∧ 0 < K ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < Cp ∧
      ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
        {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
        (T : Packet8NativeTrajectoryAt hb hx w d),
      T.support = support → T.scale.val ≤ cap →
      ∀ {κFlow ρFlow B r : ℝ}
        (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow),
      T.normalization.Z = flow.referenceNormalization → flow.UniformBounds B r →
      B * flow.dBeta ^ 2 ≤ ε →
      (∀ j, |T.normalization.z j| ≤ 1 / 100) ∧
      ∀ {κ cg : ℝ}, 0 ≤ κ → κ ≤ K → cΓ ≤ cg →
      ∀ j, let s := infraredScale T.native.shell j
        SourceRGShellBounds T.native j κ c₁ cg (T.shells j) ∧
        (∀ l m : JetLeg × Pt, ‖(sourceRGPairing T.native T.shells j).value l m‖ *
          jetKernelOneStepLineWeight κ s (l.2 - m.2) ≤
          Cp * s ^ (1 + (l.1.2.order + m.1.2.order))) ∧
        (∀ (l m : JetLeg) (z : ℤ × ℤ),
          ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
            jetKernelOneStepLineWeight κ s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order))) := by
  obtain ⟨cap, η, κ₀, c₁, cΓ, Cp, hcap, hη, hκ₀, hc₁, hcΓ, hCp, hCaps⟩ :=
    runningShellCaps_of_supportBound support hsupport
  refine ⟨cap, min η (1 / 100), 2 * κ₀, c₁, cΓ, Cp, hcap, lt_min hη (by norm_num), by positivity,
    hc₁, hcΓ, hCp, ?_⟩
  intro F β x y hb hx w d T hSupport hScale κFlow ρFlow B r flow hZ hB hCold
  have hScalar := T.scalar_cap_of_matched flow hZ hB
  refine ⟨fun j => (hScalar j).trans (hCold.trans (min_le_right _ _)), ?_⟩
  intro κ cg hκ hK hGram j s
  obtain ⟨hShell, hPoint⟩ := hCaps T hSupport hScale
    (fun j => (hScalar j).trans (hCold.trans (min_le_left _ _))) true j
  have hp (l m : JetLeg × Pt) : ‖(sourceRGPairing T.native T.shells j).value l m‖ *
      jetKernelOneStepLineWeight κ s (l.2 - m.2) ≤ Cp * s ^ (1 + (l.1.2.order + m.1.2.order)) := by
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hPoint l m)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _))
  refine ⟨SourceRGShellBounds.gram_mono (lastMode_sourceShellBounds_weakenWeight hκ hK hShell) hGram, hp, ?_⟩
  intro l m z
  simpa only [sourceRGPairing, sourceRGShellPairing, sub_zero] using hp (l, z) (m, 0)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
