-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.FiniteWindowStagedCarryGuardOnShortLag
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceStoppedRemergeShortLagInnerR0Cap

public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedGuards

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPreparedKineticLimits

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatBetaCeiling

public import TiltedIsing.Impl.RG.StoppedRemergeShortLagInnerR0Cap

import Mathlib.Tactic

public section

open Filter

open scoped Topology

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun.PlaneContract Packet7R1

/-- Trace selection variant of the declaration at `FiniteWindowStagedCarryGuardOnShortLag.lean`. -/
theorem packet9StagedCarryGuard_on_shortLag_forTrace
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
    ∃ d > (0 : ℝ), Packet9StagedCarryGuard sel.P d := by
  intro ε hε hsmall hSelected F hF D₀ sel
  let I := (hSelected F hF).choose
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap_forTrace hBulk hL hksw hPrinted F hF
  obtain ⟨r, C, hr, hC, hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    I.hRun.support hPrinted).choose_spec.2 sel hScale
  exact packet9StagedCarryGuard_of_flatBeta sel.P D₀ C r hC hr hFlat

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
