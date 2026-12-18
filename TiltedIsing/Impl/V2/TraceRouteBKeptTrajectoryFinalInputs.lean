-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryFinalInputs
import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryFinalInputs
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceStoppedRemergeShortLagInnerR0Cap
public import TiltedIsing.Impl.V2.TraceFiniteWindowSignedShellRatioTransportedFromPassages

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryKeptInputsSupplied

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryAction

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedConservedCuts

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedConservedLocal

import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryKeptInputsSupplied

import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryRawCutPriceOne

import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryShortLagVariation

import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryShortLagSharedPredecessor

import TiltedIsing.Impl.RG.RouteBReferenceGeneratedOrdinarySuccessor

import TiltedIsing.Impl.RG.FiniteWindowMarkedSelectedPlaneLimits

import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalVacuumLogOnSelected

import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHistoryOnSelected

import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactSummability

import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer

open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

open scoped BigOperators ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3

/-- Trace selection variant of the declaration at `RouteBKeptTrajectoryFinalInputs.lean`. -/
theorem routeB_keptTrajectory_withFinalInputs_on_shortLag_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData),
    let sel := (hSelected F hF).choose.hRun.selection
    ∃ d > (0 : ℝ), ∃ Z, P267RatioPeriodPassage sel.P d Z ∧
      ∃ κ κ' ρ B : ℝ, RouteBKeptPhysicalLogOrdersWithFinalInputsOn sel.P d Z κ κ' ρ B := by
  intro ε hε hsmall hSelected F hF D₀ sel
  let I := (hSelected F hF).choose
  let P := sel.P
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap_forTrace hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    I.hRun.support hPrinted).choose_spec.2 sel hScale
  obtain ⟨dZ,hdZ,Z,hCut,hPeriod,hNative,hBallUV⟩ :=
    packet9RatioPassagesShellBallAndUV_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀
  exact keptTrajectory_withFinalInputs_of_flatBeta_and_ratioPassages P D₀ ε C r dZ
    hε hsmall hC hr hdZ hFlat Z hCut hPeriod hNative
    (fun i g hg m hm J band hJ => (hBallUV i g hg hm J band hJ).1)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
