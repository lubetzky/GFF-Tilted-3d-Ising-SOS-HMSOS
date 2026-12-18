-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueAssembly
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceRouteBKeptTrajectoryFinalInputs

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryAction

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryRowSumAction

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueTarget

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryFinalInputs

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer

open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

open scoped BigOperators ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3

/-- Trace selection variant of the declaration at `RouteBPhysicalTrajectoryGlueAssembly.lean`. -/
theorem routeB_calibrationOrderComparison_onShortLag_of_approvedInputs_forTrace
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
      ∃ hPhysical : RouteBPhysicalLogOrdersOn sel.P d Z,
        RouteBCalibrationOrderComparisonOnMember sel.P d Z hPhysical := by
  intro ε hε hsmall hSelected F hF D₀ sel
  obtain ⟨d,hd,Z,hPeriod,κ,κ',ρ,B,hFinal⟩ :=
    routeB_keptTrajectory_withFinalInputs_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀
  have hPhysical : RouteBPhysicalLogOrdersOn sel.P d Z := by
    intro i g hg D j m hm
    obtain ⟨T,-,-,-,-,-,-,-,-,-,-,-,-,-,hMarked⟩ := hFinal i g hg (max 2 m) (le_max_left _ _)
    exact ⟨_,_,(hMarked j m hm (le_max_right _ _)).2.2⟩
  exact ⟨d,hd,Z,hPeriod,hPhysical,routeB_calibrationOrderComparisonOnMember_of_keptGlue sel.P d Z
    κ κ' ρ B (routeB_keptGlueOn_of_finalInputs sel.P d Z κ κ' ρ B hFinal) hPhysical⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
