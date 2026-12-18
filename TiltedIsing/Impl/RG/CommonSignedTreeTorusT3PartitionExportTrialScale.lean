-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSourcedPrefixCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedWideShells
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8CausalBulk
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Curvature
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalMember

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- Intersect a trial extension with a support-dependent scale ceiling and
retain the inequality on the member certified by that very trial. -/
@[expose] def S8SelectionTrialExtension.withSupportScale
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (extension : S8SelectionTrialExtension F W) (cap : {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :
    S8SelectionTrialExtension F W where
  scale support pressure := ⟨min (extension.scale support pressure).val (cap support).val,
    lt_min (extension.scale support pressure).property (cap support).property⟩
  parameter := extension.parameter
  degree := extension.degree
  Result S := extension.Result S ∧ S.s.val ≤ (cap S.support).val
  certify S hScale hParameter hDegree hRate hFast hEnvelope hExternal hMarked := by
    obtain ⟨Y, hY, hResult⟩ := extension.certify S (hScale.trans (min_le_left ..)) hParameter
      hDegree hRate hFast hEnvelope hExternal hMarked
    exact ⟨Y, hY, fun hPos => ⟨hResult hPos, hScale.trans (min_le_right ..)⟩⟩

/-- The regular shell, prepared ordinary prefix and terminal curvature have
positive scale ceilings depending only on the support parameter. -/
@[expose] noncomputable def s8StoppedScalarSupportScale (support : {x : ℝ // 0 < x}) : {x : ℝ // 0 < x} :=
  let wide := Packet8NativeTrajectoryAt.runningSource_wideShellInputs_of_matched support.val support.property
  let ordinary := Packet8NativeTrajectoryAt.nativePrepared_allOrdinaryCaps_of_causalEndpoint
    support.val support.property
  let curvature := physicalT2_remainingCurvature_of_member support.val support.property
  ⟨min wide.choose (min ordinary.choose curvature.choose),
    lt_min wide.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
      (lt_min ordinary.choose_spec.choose_spec.1 curvature.choose_spec.1)⟩

/-- The selected terminal chart receives its curvature inequality at the
reference divisor of the actual stopping shell. -/
theorem s8Stopped_terminalCurvature_of_supportScale
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    (hs : S.s.val ≤ (s8StoppedScalarSupportScale S.support).val)
    {β : ℝ} {N : ℕ} (p : S8SelectorPoint S N β) :
    let A := movingNativeChart (S.P.O p.i p.y)
    ∀ (V : JetKernel A.shell.p)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (hHistory : PhysicalT3ReferenceHistory A V u)
      (hz : ∀ j, ‖KernelChart.z (u j).1‖ ≤ 1 / 4)
      (hJ : 0 < p.frame.J),
    let μ i := physicalT3NativeMomentum p.G A i
    let L i := linearDispersion A.shell (p.G.grid i).1 (μ i)
    let Q i := localDispersion A.shell (p.G.grid i).1 (μ i) - L i
    let Z := criticalComplexCumulativeNormalization (physicalShellRatio (u p.frame.J).1) (p.frame.J - 1)
    ∀ i, nativeAdaptedInfraredCutoff A p.frame.J (μ i) ≠ 0 →
      ‖Q i / Z‖ ≤ (1 / 2) * ‖L i‖ := by
  intro A V u hHistory hz hJ μ L Q Z i hCut
  let curvature := physicalT2_remainingCurvature_of_member S.support.val S.support.property
  have hScale : S.s.val ≤ curvature.choose :=
    (hs.trans (min_le_right ..)).trans (min_le_right ..)
  have hj : p.frame.J - 1 + 1 = p.frame.J := by omega
  have hZ := hHistory.scalar_normalization p.frame.J (p.frame.J - 1) (Nat.sub_le ..)
  dsimp only [Z]
  rw [hZ]
  have h := curvature.choose_spec.2 W S.s S.b S.P hScale p.i p.y
    (fun j => KernelChart.z (u j).1) hz (p.frame.J - 1) (p.G.grid i).1 (μ i)
  dsimp only at h
  rw [hj] at h
  exact (h hCut).trans (by linarith only [norm_nonneg (L i)])

end TiltedIsing.Impl.RG.Packet3

end
