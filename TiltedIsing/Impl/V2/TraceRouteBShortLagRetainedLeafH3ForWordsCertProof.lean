-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBShortLagRetainedLeafH3ForWordsCertProof
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceStoppedRemergeShortLagInnerR0Cap

public import TiltedIsing.Impl.RG.RouteBShortLagRetainedLeafH3ForWordsCert

import TiltedIsing.Impl.RG.RouteBShortLagExchangedRegrouping

import TiltedIsing.Impl.RG.RouteBSelectedUVFirstAnnularOrders

import TiltedIsing.Impl.RG.RouteBReferenceLocalizedReadout

import all TiltedIsing.Impl.RG.RouteBShortLagIncomingH3

import TiltedIsing.Impl.RG.RouteBReferenceScalarState

import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverTransport

import TiltedIsing.Impl.RG.RouteBReferenceSelectedPairingReadout

import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarFourier

import TiltedIsing.Impl.RG.RouteBReferenceWardPairTransport

public import TiltedIsing.Impl.RG.RouteBReferenceIncomingH3ScaleCap

import TiltedIsing.Impl.RG.RouteBShortLagRetainedReceiverWords

import TiltedIsing.Impl.RG.StoppedRemergeShortLagInnerR0Cap

import TiltedIsing.Impl.RG.RouteBReferenceSelectedShellLineMass

import TiltedIsing.Impl.RG.RouteBReferenceSelectedTrimHistory

public section

open MeasureTheory Set TiltedIsing.Impl.Height

open scoped ENNReal

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- Trace selection variant of the declaration at `RouteBShortLagRetainedLeafH3ForWordsCertProof.lean`. -/
theorem routeB_shortLagLeafH3_of_incoming_and_physicalExitForWordsCert_at_retainedCap_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let I := (traceShortLagPickV2_1_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
      ε hε hsmall).choose
    let sel := I.hRun.selection
    ∀ hIncoming : Packet9RouteBSelectedLocalizedIncoming I.hRun.support.val,
    sel.s.val ≤ (packet8RouteBReferenceIncomingH3ScaleCap
      I.hRun.support hPrinted hIncoming).val →
    ∀ (band ρ : ℝ), 0 < band → 2 * band < Real.pi →
    RouteBTransportedLeafH3AtForWordsCert sel.P band ρ := by
  intro ε hε hsmall I sel hIncoming hScale band ρ hb hbπ
  have hCompactCap := packet10_selectedShortLagFamily_scale_le_routeBCompactCap_forTrace
    hBulk hL hksw hPrinted F hF
  have hCaps : sel.s.val ≤ min
      (routeB_selectedReceiverAbsoluteRows_of_localizedIncoming
        I.hRun.support.val I.hRun.support.property hPrinted hIncoming).choose
      (routeB_selectedItem5Plane_hasSum_BBFRows_of_proposition10
        I.hRun.support.val I.hRun.support.property hPrinted).choose := hScale
  exact routeB_transportedLeafH3ForWordsCert_on_member_of_retainedCaps I.hRun.support hPrinted sel.P hIncoming
    (le_min_iff.mp hCaps).1 (le_min_iff.mp hCaps).2 hCompactCap band ρ hb hbπ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
