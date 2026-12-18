-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.DensityShortLagWardChecklistClosure
public import TiltedIsing.Impl.V2.TraceShortLagDressing

public import TiltedIsing.Impl.RG.DensityShortLagChecklist

import TiltedIsing.Impl.RG.DensityShortLagWardFromRetainedCaps

import TiltedIsing.Impl.RG.StoppedRemergeScaleCap

import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart

import all TiltedIsing.Impl.RG.AtomicDensityStoppedScaleCap

import TiltedIsing.Impl.Reference.SelectedOrdinaryInputBound

import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Metric Set

open TiltedIsing.Impl.Reference GMT17Printed GMT20Parameters Packet7R1

open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Brouwer

/-- Trace selection variant of the declaration at `DensityShortLagWardChecklistClosure.lean`. -/
theorem packet8_shortLagLeaf_wardClauses_of_approvedInputs_forTrace
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hBulk := weightedBulkLocalStatisticsInput_holds
    let hL := freeLiquidLawExistenceInput_holds
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let volume (F : Family) (hF : Admissible F) :=
      let support := (I F hF).hRun.support
      selectedNativeOneSourceComplexDisc_with_finiteDensityLimits_of_proposition10
        support.val support.property hPrinted
    let disc (F : Family) (hF : Admissible F) :=
      let P := I F hF
      let hs : P.hRun.selection.s.val ≤ (volume F hF).choose := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hScale, _⟩ :=
          (hSelected F hF).choose_spec
        have hSampled : P.hRun.selection.s.val ≤
            (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val :=
          hScale.trans (min_le_left ..)
        exact (packet8AtomicDensityStoppedScaleCap_spec hSampled).2.2.2.1
      (volume F hF).choose_spec.2 P.hRun.selection.P hs
    let endpoints (F : Family) (hF : Admissible F) (R : ℝ) :=
      let member := (I F hF).hRun.selection.P
      packet8_shortLagWardEndpointTests_of_selectedMember member
        (fun i => (packet7C3Parameters (packet7C3SelectedChart member i)).toWard 0)
        (disc F hF).choose_spec.choose_spec.1.1 R
    ∀ F hF, let hDisc := disc F hF
      let D := packet7C3SelectedChart (I F hF).hRun.selection.P
      ∃ R > 0, let hEndpoints := endpoints F hF R
        let uv := hEndpoints.choose_spec.2.2.choose
        let A := hEndpoints.choose_spec.2.2.choose_spec.choose
        ∃ r s : ℝ, 0 < r ∧ r ≤ hEndpoints.choose ∧ 0 < s ∧ s ≤ r ∧ ∃ S,
          (∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j, ContinuousOn (S i w g j) (ball 0 R)) ∧
          Packet8ShortLagMovingColumns D hDisc.choose_spec.choose r R S ∧
          Packet8ShortLagTerminalTests r R S ∧
          Packet8ShortLagRealWard R s uv A S := by
  intro hBulk hL ε hε hsmall hSelected I volume disc endpoints F hF
  let P := I F hF
  let member := P.hRun.selection.P
  let support := P.hRun.support
  obtain ⟨hWeights, _, hRemerge, hVac, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hMass, hCarry, _⟩ := (hSelected F hF).choose_spec
  have hR0 := hRemerge.trans (packet10StoppedP188RemergeScaleCap_le_innerR0 support hPrinted)
  let r0 := (packet7C3SelectedR0WithIncrementRate_of_proposition10
    support.val support.property hPrinted).choose_spec.2
  obtain ⟨a, ha, hIncrement, _⟩ := r0.choose_spec.2.2 _ _ _ member hR0
  have hRate := packet7R0QuarticIncrementRate_of_ball ha hIncrement
  have hDensity : (s8ExactChartDensitySet F hF).Nonempty := by
    unfold s8ExactChartDensitySet
    exact Set.insert_nonempty _ _
  obtain ⟨p, hp⟩ := hDensity
  have hWeight : Nonempty P.weights.weights := by
    change Nonempty ((hSelected F hF).choose.weights.weights)
    rw [hWeights, s8PreparedWeightSet_exactChart_weights]
    have hChart := Packet3.fixedZeroExactChartRadius_pos (s8ExactChartDensitySet F hF)
      (s8ExactChartDensitySet_compact F hF)
    exact ⟨⟨_, ⟨(⟨p, hp⟩, ⟨0, mem_closedBall_self hChart.le⟩), rfl⟩⟩⟩
  let i₀ : P.weights.weights × DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b :=
    ⟨Classical.choice hWeight, ⟨0, by
      simpa [physicalChartParameterNorm] using mul_nonneg member.hb.le P.hRun.selection.s.property.le⟩⟩
  let rDisc := (disc F hF).choose_spec.choose_spec
  obtain ⟨r, hr, hrEnd, S, hProfiles, hMoving, hTerminal, hReal⟩ :=
    packet8_shortLagWardClauses_of_retainedCaps member support.property hPrinted hR0 hVac hCarry
      hMass hRate i₀ ε hε hsmall rDisc.1.1 rDisc.1 1
  exact ⟨1, one_pos, r, r, hr, hrEnd, hr, le_rfl, S, hProfiles.2.1, hMoving, hTerminal, hReal⟩

end TiltedIsing.Impl.RG.Weak51
