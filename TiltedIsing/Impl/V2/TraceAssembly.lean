-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoefficientRgFullReduction
public import TiltedIsing.Impl.V2.TraceSource
public import TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
public import TiltedIsing.Impl.RG.JointLawFromProducers
public import TiltedIsing.Impl.RG.GaussianUVYNativeDensity
import TiltedIsing.Impl.Transfer.HmsosLeafFullFieldTightness
import all TiltedIsing.Impl.RG.HeightCovarianceTracedOn
import TiltedIsing.Impl.RG.WardChain
import TiltedIsing.Impl.RG.HeightCovarianceGlue
import TiltedIsing.Impl.RG.HeightCovarianceFinal
import TiltedIsing.Impl.RG.HeightCurrentGaussianLimit
import TiltedIsing.Impl.V2.CoefficientRgCoreFromGMT17
import TiltedIsing.Impl.V2.DiagonalLocalLimit
import TiltedIsing.Impl.Probability.SeparatedIncrementHmsosMoment

public section

namespace TiltedIsing.V2

open Filter Topology MeasureTheory ProbabilityTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Height
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.Probability
open scoped NNReal

/-- Keep the scalar spectral amplitude and inverse transpose in the chart
of the stopped trajectory when taking the two GFF limits. -/
private theorem traceHeightLimits_of_edgeAndAnnular (ν : StationaryErgodicLozengeLaw) (N : AdaptedInfraredCutoffData)
    (B : CoefficientRgBulkSourceResponseData ν)
    {f : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hf : EdgeSpectralDensity ν f)
    (he : EdgeSpectralExpansion (fun p r s => f r s (momentumTorusPoint p))
      (packet8HeightDispersionOfChart N))
    (hP9 : Packet10AnnularEdgeSourceCumulantAt ν) :
    let AD := packet8HeightDispersionOfChart N
    let μ := hmsosDiagonalHeightLaw ν
    ∃ d a L, CenteredHeightScalarSpectralDensity μ d a AD ∧
      HmsosInverseTranspose AD L ∧ CoefficientRgLogHeightVariance μ a AD L ∧
      let σ := Real.sqrt (a / |LinearMap.det AD.toLinearMap|)
      HasGFFScalingLimit μ σ L ∧ LocalGffLimit μ σ L := by
  intro AD μ
  obtain ⟨d, a, hs⟩ := hmsosDiagonalHeightScalarSpectralDensity_of_edgeExpansion B hf AD he
  obtain ⟨L, hL, hv, hp, _⟩ :=
    hmsosDiagonalHeightMomentsAndExhaustionTightness_of_scalarSpectralDensity ν hs
  have h8 : Packet10HeightCovarianceAt ν AD := packet8HeightCovarianceAt_of_scalarSpectralDensity ν hs
  obtain ⟨a', L', hp', hg⟩ :=
    packet10_hasGFFScalingLimit_of_heightCovariance_and_edgeCumulants ν AD h8 hP9
  let σ := Real.sqrt (a / |LinearMap.det AD.toLinearMap|)
  have hG : HasGFFScalingLimit μ σ L := by
    intro m F hF
    have hl := hg m F hF
    have eq : Matrix.of (fun i j => gffCovariance σ L (F i) (F j)) =
        Matrix.of (fun i j => gffCovariance
          (Real.sqrt (a' / |LinearMap.det AD.toLinearMap|)) L' (F i) (F j)) := by
      ext i j
      exact tendsto_nhds_unique
        (hp.2.2 ⟨F i,(hF i).1,(hF i).2.1⟩ ⟨F j,(hF j).1,(hF j).2.1⟩ (hF i).2.2 (hF j).2.2).2
        (hp'.2.2 ⟨F i,(hF i).1,(hF i).2.1⟩ ⟨F j,(hF j).1,(hF j).2.1⟩ (hF i).2.2 (hF j).2.2).2
    refine ⟨?_,?_⟩
    · rw [eq]
      exact hl.1
    · have hgg := congrArg (multivariateGaussian 0) eq
      simpa only [hgg,σ,μ] using hl.2
  exact ⟨d,a,L,hs,hL,hv,hG,diagonalLocalLimitStatement μ σ L
    (hmsosDiagonalHeightLaw_centered_root ν) (hmsosDiagonalHeightLaw_stationaryBoundedGradient ν).stationary
    (tied_of_card μ a AD L hs.amplitude_pos hv) hG⟩

/-- Assemble the trace package when the covariance and annular estimates
are supplied on the stopped selections carrying the source bounds. -/
theorem tracePackageV2_1_of_stoppedInputs
    (I : ∀ (F : Family) (hF : Admissible F), Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hDressing : ∀ F hF, TraceDressingBoundV2_1 (I F hF).hRun.selection)
    (hFirst : ∀ F hF, P188.Along (I F hF).hRun.selection fun _ T => TraceFirstStepV2_1 T)
    (hCorrected : ∀ F hF, Packet8AtomicCorrectedOn (I F hF))
    (hShell : ∀ F hF, Packet9SelectedNativeSourceShellByEdgeSetOn (I F hF))
    (hCausal : ∀ F hF, Packet8SelectedCausalFlowCapsAlongWithRunningDisc (I F hF).hRun.selection)
    (hCharacter : ∀ D : AdaptedInfraredCutoffData, Packet8UVYNativeCharacterReadout D)
    (hNative : ∀ F hF, Packet8NativeInputsForP8On (I F hF))
    (hAnnular : ∀ F hF, ∃ β₉ : ℝ,
      Packet10AnnularEdgeSourceCumulantProducer
        (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
          (I F hF).toPacket10SectorLawStoppedProducerInputsOn β₉)) :
    TracePackageV2_1 := by
  intro F hF
  let P := I F hF
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let S := P.hRun.selection
  obtain ⟨C, s₀, M, base, hC, hs₀, hM, hSource⟩ :=
    traceColdSourceV2_1 P (hDressing F hF) (hFirst F hF) (hCorrected F hF)
      (hShell F hF) (hCausal F hF)
  obtain ⟨m, L, ρ, σ, r, hm, _, _, hr, hr₁, a, c, K, s, _, β₈, hMember⟩ :=
    packet8_traced_inputs_of_stoppedForP8On P (hNative F hF)
  obtain ⟨β₉, hAnnularAt⟩ := hAnnular F hF
  let β₀ := max base (max β₈ β₉)
  have hBase : base ≤ β₀ := le_max_left _ _
  have hCut₈ : β₈ ≤ β₀ := (le_max_left ..).trans (le_max_right ..)
  have hCut₉ : β₉ ≤ β₀ := (le_max_right ..).trans (le_max_right ..)
  refine ⟨Q.weights, C, s₀, S.B.val, S.q.val, M, hC, hs₀, S.B.property, S.q.property, hM, ?_⟩
  filter_upwards [hSource β₀ hBase, eventually_ge_atTop S.start, eventually_ge_atTop
    (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q β₀).threshold]
    with β hAt hStart hβ
  refine ⟨S.cold β hStart, ?_⟩
  intro x y hx
  let hb := S.cold β hStart
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  let U := Q.pressureChart β A.stopped hb x y hx
  let ν := U.data.law A.point.val A.point.property
  obtain ⟨hd, hCanonical, hMatched, hShell, hFirst, hCorrected, hCaps, hDress,
    hGerm, hSum, hResponse⟩ := hAt hβ hb x y hx
  obtain ⟨W, ⟨J⟩⟩ := hMember β ((max_le_max le_rfl hCut₈).trans hβ) hb x y hx
  obtain ⟨f, hf, _⟩ := exists_edgeSpectralDensity _ J.bulk
  have hUV : Packet8GaussianUVInputMeasured A.trajectory.native :=
    ⟨packet8UVScalarJointAnalytic_finiteCutoff _,
      packet8UVYBoundAndLimits_of_nativeCharacterReadout _ (hCharacter _)⟩
  obtain ⟨hSeries, hSampled, hUVSeries⟩ := J.lattice J.corrected
  have hExpansion := packet8_edgeSpectralExpansion_of_inputs hf A.matched W.density
    W.readsNative hm W.edgeWeight_lower (W.cold_small.trans_le (min_le_left _ _))
    (W.density.coupling_small.trans_lt (W.cold_small.trans_le (min_le_right _ _)))
    hr hr₁ J.ward (J.uv_multiplier hUV) J.plane_readout J.marked_comparison hSeries hSampled hUVSeries
  have hHeight := traceHeightLimits_of_edgeAndAnnular ν A.trajectory.native J.bulk hf hExpansion
    (hAnnularAt β ((max_le_max le_rfl hCut₉).trans hβ) hb x y hx)
  dsimp only at hd ⊢
  rw [hd]
  refine ⟨ν, ⟨U.data.weights A.point.val A.point.property,
    U.weights_mem A.point.val A.point.property⟩, A.trajectory, A.localLimit, A.mixing, A.density,
    hCanonical, ⟨hMatched, hShell, hFirst.1, hFirst.2, hCorrected, ?_⟩, ?_,
    hGerm, hSum, hResponse, hHeight⟩
  · simpa only [← hd] using hCaps
  · simpa only [← hd] using hDress

end TiltedIsing.V2
