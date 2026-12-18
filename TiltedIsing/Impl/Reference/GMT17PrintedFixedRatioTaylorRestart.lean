-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTopRevised
public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksShift
import all TiltedIsing.Impl.RG.CoefficientRgCurvatureSampledSuffix
import all TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
import Mathlib.Tactic

/-! # Restart of the physical Taylor prefix at its radial matching seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG

/-- The physical recursion after its matching integration is exactly
the shifted recursion initialized with that integration's -trimmed
seed. The pairing history is shifted without recomputing the incoming
ratio. At step j + 1 of the original recursion this gives step j of the
restart, before the outgoing divisor (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioTaylorRestartV2_raw
    (D : AdaptedInfraredCutoffData) (u z : ℕ → ℝ) (j : ℕ) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let t : ℕ → ℝ := fun k => Δ * u k
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let K := ((criticalCanonicalReferenceUnrescaled D t z 0).normalize (1 + (z 1 : ℂ))).trim D.shell 1
    let g := jetKernelCanonicalIntegration (fun i => criticalCanonicalReferencePairing D z (1 + i))
    let E := jetPropagatorMarkShiftShell D.shell 1
    let H := jetPropagatorMarkShiftHistory (criticalCanonicalReadoutHistory t z (1 + j)) 1
    criticalCanonicalReferenceUnrescaled D t z (1 + j) =
      g.integration j ((JetKernel.localize D.shell.p (infraredScale E j) (H.localCoefficients j)).add
        (jetFlowFromWithSampling g E H K j)) := by
  intro Δ t
  letI : JetSamplingKernel := jetF54SamplingKernel D
  intro K g E H
  let f := criticalCanonicalReferencePairing D z
  let G := jetKernelCanonicalIntegration f
  let H₀ := criticalCanonicalReadoutHistory t z (1 + j)
  let Z := JetKernel.zero D.shell.p
  have hzero : G.integration 0 (G.flowInput D.shell H₀ Z 0) =
      criticalCanonicalReferenceUnrescaled D t z 0 := rfl
  have hbase : G.irrelevantFlow D.shell H₀ Z 1 = K := by
    have hz : H₀.normalization 0 = 1 + (z 1 : ℂ) := by
      simp [H₀, criticalCanonicalReadoutHistory, criticalPureReferenceHistory]
    rw [JetKernelIntegration.irrelevantFlow_succ, JetKernelIntegration.flowOutput, hzero, hz]
  have hSuffix : G.irrelevantFlow D.shell H₀ Z (1 + j) =
      jetFlowSampledSuffix G D.shell H₀ 1 K j := by
    rw [jetFlowSampledSuffix_eq_irrelevantFlow G G D.shell H₀ Z 1 j (fun _ _ _ => rfl), hbase]
  have hShift : jetFlowSampledSuffix G D.shell H₀ 1 K j =
      jetFlowFromWithSampling g E H K j :=
    sampledSuffix_eq_shiftedFlow D f H₀ H₀ K 1 j (fun _ _ => rfl) (fun _ _ => rfl)
  change G.integration (1 + j) (G.flowInput D.shell H₀ Z (1 + j)) = _
  rw [JetKernelIntegration.flowInput, hSuffix, hShift, ← jetPropagatorMarkShiftShell_scale]
  exact (jetPropagatorMarkShift_integration f 1 j _).symm

end TiltedIsing.Impl.Reference.GMT17Printed
