-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.DensityShortLagStrengthenedComparison
public import TiltedIsing.Impl.V2.TraceShortLagDressing

public import TiltedIsing.Impl.RG.DensityShortLagStrengthenedSelection

public import TiltedIsing.Impl.RG.DensityShortLagPrimitiveSignedSplit

import TiltedIsing.Impl.RG.DensityShortLagBirthPinnedTrack

import TiltedIsing.Impl.RG.DensityShortLagBirthSelectedDiagonal

import TiltedIsing.Impl.RG.DensityShortLagPinnedEndpoint

import TiltedIsing.Impl.RG.DensityShortLagPinnedCharge

import TiltedIsing.Impl.RG.DensityShortLagStoppedCurvatureUnit

import TiltedIsing.Impl.RG.DensityShortLagFixedPriceLinear

import TiltedIsing.Impl.RG.DensityShortLagUnitExhaustion

import TiltedIsing.Impl.RG.AtomicDensityCouplingOn

import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible

import all TiltedIsing.Impl.RG.RouteBMatchedBudget

import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Packet3.Item5PrescribedExpansion FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference GMT17Printed Packet7R1

open scoped ENNReal Topology

/-- Trace selection variant of the declaration at `DensityShortLagStrengthenedComparison.lean`. -/
theorem packet8_shortLagPrimitiveComparison_on_canonicalSelection_forTrace
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    Packet8ShortLagPrimitiveComparisonOn
      (traceShortLagPickV2_1_of_approvedInputs
        hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall).choose := by
  let pick := traceShortLagPickV2_1_of_approvedInputs
    hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
  let P := pick.choose
  obtain ⟨hWeights, _, hRemerge, _, hQuartic, _, _, _, _, _, hMark, _, _, _, _, _, hShort, _, _, _,
    C, _, hEnvelope, _, _, hCausal, hDegree, hUV, _⟩ := pick.choose_spec
  obtain ⟨B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hFlow⟩ := hCausal
  have hNonempty : Nonempty P.weights.weights := by
    rw [hWeights, s8PreparedWeightSet_exactChart_weights]
    have hD : (s8ExactChartDensitySet F hF).Nonempty := by
      unfold s8ExactChartDensitySet
      exact Set.insert_nonempty _ _
    obtain ⟨ρ, hρ⟩ := hD
    have hr := fixedZeroExactChartRadius_pos _ (s8ExactChartDensitySet_compact F hF)
    exact ⟨⟨_, ⟨(⟨ρ, hρ⟩, ⟨0, Metric.mem_closedBall_self hr.le⟩), rfl⟩⟩⟩
  exact packet8_shortLagPrimitiveComparison_of_retainedUnitDegreeAndOrdinaryUV P hPrinted hQuartic
    hMark hNonempty hRemerge hShort hEnvelope hB hM hK hPlanar hCp hGram hFlow hDegree hUV

end TiltedIsing.Impl.RG.Weak51
