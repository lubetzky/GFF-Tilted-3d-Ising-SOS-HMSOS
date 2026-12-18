-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOuterRows

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Weak51

/-- The stopped line and pointwise estimates apply at one common rate on
the same causal trajectory. One temperature event ensures the scalar
radius of the pointwise estimate at every selected member. -/
theorem s8Stopped_commonRateShells_of_selectedBounds
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {B e K Kpoint c₁ cPlanar Cp : ℝ} (hB : 0 ≤ B) (he : 0 < e)
    (hK : 0 ≤ K) (hKpoint : K ≤ Kpoint)
    (hPoint : ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
      {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d),
      T.support = S.support.val → T.scale = S.s → (∀ j, |T.normalization.z j| ≤ e) →
      ∀ j (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight Kpoint (infraredScale T.native.shell j) z ≤
          Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order))) :
    ∀ᶠ β : ℝ in atTop,
      ∀ {x y κ ρ r Kline : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
        {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d)
        (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
        T.support = S.support.val → T.scale = S.s →
        T.normalization.Z = flow.referenceNormalization → flow.UniformBounds B r →
        flow.dBeta ≤ coefficientRgMovingScale S.Cd S.cd β → K ≤ Kline →
        (∀ j, SourceRGShellBounds T.native j Kline c₁ cPlanar (T.shells j)) →
        (∀ j, SourceRGShellBounds T.native j K c₁ cPlanar (T.shells j)) ∧
        (∀ j (l m : JetLeg) (z : ℤ × ℤ),
          ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
            jetKernelOneStepLineWeight K (infraredScale T.native.shell j) z ≤
            Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order))) := by
  let cold β := coefficientRgMovingScale S.Cd S.cd β
  have hCold : Tendsto cold atTop (nhds 0) :=
    firstBulkRate_tendsto_zero S.Cd S.cd S.cd.property
  have hSquare : Tendsto (fun β => B * (cold β) ^ 2) atTop (nhds 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := B)).mul (hCold.pow 2)
  filter_upwards [hSquare.eventually_le_const he] with β hβ
  intro x y κ ρ r Kline hb hx w d T flow hSupport hScale hZ hFlow hd hKline hLine
  have hRatio j : |T.normalization.z j| ≤ e :=
    (T.scalar_cap_of_matched flow hZ hFlow j).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ flow.dBeta_pos.le hd 2) hB).trans hβ)
  refine ⟨?_, fun j l m z => ?_⟩
  · intro j
    obtain ⟨⟨hSupp, ⟨control⟩⟩, hSmooth⟩ := hLine j
    exact ⟨⟨hSupp, coefficientRgReferenceTreeControl_of_smallerWeight control hK hKline⟩, hSmooth⟩
  · exact (mul_le_mul_of_nonneg_left (uvPlaneExit_lineWeight_mono hKpoint z)
      (norm_nonneg _)).trans (hPoint T hSupport hScale hRatio j l m z)

end TiltedIsing.Impl.RG.Packet3
