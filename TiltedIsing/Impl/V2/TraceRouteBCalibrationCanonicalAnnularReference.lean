-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBCalibrationCanonicalAnnularReference
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceRouteBCalibrationPhysicalPredecessorsOnShortLag

public import TiltedIsing.Impl.RG.RouteBCalibrationAnnularReferenceOnTrace

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Packet3 FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

/-- Trace selection variant of the declaration at `RouteBCalibrationCanonicalAnnularReference.lean`. -/
theorem packet9RouteB_calibrationAnnularReference_of_shortLag_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let P := (traceShortLagPickV2_1_of_approvedInputs hF hL
      honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall).choose
    ∀ (hIncomingOnBand : Packet9RouteBSelectedLocalizedIncoming P.hRun.support.val),
      ∃ d > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ Z,
        ∃ hPhysical : RouteBPhysicalLogOrdersWithPredecessorsOn P.hRun.selection.P d Z,
          ∀ (i : P.weights.weights × DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b)
            (g : ℝ) (hg : |g| < d), |g| < δ →
            Packet9RouteBCalibrationAnnularReferenceAt P.hRun.selection.P hPhysical i g hg := by
  intro ε hε hsmall P hIncomingOnBand
  have hSelected := (traceShortLagPickV2_1_of_approvedInputs hF hL
    honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
    hksw hPrinted ε hε hsmall).choose_spec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPrices⟩ := hSelected
  obtain ⟨_, _, _, _, _, _, _, _, hIncomingCaps⟩ := hPrices
  have hScale := (hIncomingCaps hIncomingOnBand).2
  obtain ⟨d, hd, Z, hPeriod, hPhysical⟩ :=
    routeB_physicalLogOrdersWithPredecessors_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀
  obtain ⟨δ, hδ, hRead⟩ := packet9RouteB_calibrationAnnularReference_of_incomingOnBand
    P.hRun.selection.P P.hRun.support.property hPrinted hIncomingOnBand hScale d Z hPhysical hPeriod
  exact ⟨d, hd, δ, hδ, Z, hPhysical, hRead⟩

end TiltedIsing.Impl.RG.Weak51
