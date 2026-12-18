-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryGuardedGlueAssemblyPosSeed
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceRouteBKeptTrajectoryFinalInputsWithGuardsPosSeed

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryFinalInputsWithGuardsPosSeed

import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueAssembly

public section

open Filter TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer

open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters TiltedIsing.Impl.RG.Packet3

/-- Trace selection variant of the declaration at `RouteBKeptTrajectoryGuardedGlueAssemblyPosSeed.lean`. -/
theorem routeB_keptGlueWithGuards_onShortLag_of_approvedInputsPosSeed_forTrace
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
      ∃ κ κ' ρ B : ℝ, RouteBKeptPhysicalGlueWithGuardsOnPosSeed sel.P d Z κ κ' ρ B := by
  intro ε hε hsmall hSelected F hF D₀ sel
  obtain ⟨d,hd,Z,hPeriod,κ,κ',ρ,B,hCut,hB,hρ,hWindows,hFinal⟩ :=
    routeB_keptTrajectory_withFinalInputsAndWindowGuards_on_shortLagPosSeed_forTrace hBulk hL hksw hPrinted F hF D₀
  exact ⟨d,hd,Z,hPeriod,κ,κ',ρ,B,
    routeB_keptGlueWithGuardsOn_of_finalInputsPosSeed sel.P d Z κ κ' ρ B hCut hB hρ hWindows hFinal⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
