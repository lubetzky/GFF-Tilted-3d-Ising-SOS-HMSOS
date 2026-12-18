-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagKeptGlue
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceRouteBKeptTrajectoryGuardedGlueAssemblyPosSeed
public import TiltedIsing.Impl.V2.TraceRouteBShortLagRetainedLeafH3ForWordsCertProof

public import TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagApprovedInputs

public import TiltedIsing.Impl.RG.RouteBShortLagRetainedLeafH3ForWordsCert

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryGuardedGluePosSeed

import TiltedIsing.Impl.RG.RouteBShortLagRetainedLeafH3ForWordsCertProof

import TiltedIsing.Impl.RG.RouteBKeptTrajectoryGuardedGlueAssemblyPosSeed

import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryCoupledExchangedSums

import TiltedIsing.Impl.RG.RouteBSelectedUVFirstAnnularOrders

import TiltedIsing.Impl.RG.RouteBReferenceSelectedContactsWiring

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers FiniteWindow.TwoRun PlaneContract Packet3

open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference

open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1

/-- Trace selection variant of the declaration at `CoefficientRgTheoremShortLagKeptGlue.lean`. -/
theorem shortLagCompactF54At_on_of_approvedInputs_forTrace
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) (r : ℝ) (hr : r ≤ 1) :
    let hBulk := weightedBulkLocalStatisticsInput_holds
    let hL := freeLiquidLawExistenceInput_holds
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected := traceShortLagPickV2_1_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall
    let P := hSelected.choose
    ShortLagCompactF54At P r := by
  classical
  intro hBulk hL ε hε hsmall hSelected P
  let S := P.hRun.selection
  let Index := P.weights.weights × DressedSourceParameter S.s.val S.b
  by_cases hIndex : Nonempty Index
  · let D₀ := packet7C3SelectedChart S.P (Classical.choice hIndex)
    obtain ⟨d, hd, Z, hPeriod, κ, κ', ρ, B, hGlue⟩ :=
      routeB_keptGlueWithGuards_onShortLag_of_approvedInputsPosSeed_forTrace
        hBulk hL hksw hPrinted F hF D₀
    have hIncoming := packet9RouteB_selectedLocalizedIncoming_of_approvedInputs
      P.hRun.support.val P.hRun.support.property hPrinted
    obtain ⟨_, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hConstants⟩ := hSelected.choose_spec
    obtain ⟨_, _, _, _, _, _, _, _, hCaps⟩ := hConstants
    have hH3 := routeB_shortLagLeafH3_of_incoming_and_physicalExitForWordsCert_at_retainedCap_forTrace
      hBulk hL hksw hPrinted F hF hIncoming (hCaps hIncoming).1
    exact shortLagCompactF54At_of_keptGluePosSeed P r d κ κ' ρ B hr hd Z hPeriod hGlue
      (hH3 1 r zero_lt_one (by linarith only [Real.pi_gt_three]))
  · refine ⟨1, zero_lt_one, fun i => ?_⟩
    exact (hIndex ⟨i⟩).elim

end TiltedIsing.Impl.RG.Weak51
